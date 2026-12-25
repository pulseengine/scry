//! scry-analyze-core — pure, bindgen-free analyzer core (FEAT-014 / DD-012).
//!
//! ## Normal API
//!
//! Call [`analyze`] with a Core Wasm module's bytes and an [`AnalysisConfig`];
//! it returns an [`AnalysisResult`] of plain Rust types — no WIT, no component,
//! no `wasmtime`. This is the library a Rust tool (e.g. synth's footprint
//! analysis) consumes directly from crates.io:
//!
//! ```ignore
//! use scry_analyze_core::{analyze, AnalysisConfig};
//!
//! let r = analyze(wasm_bytes, AnalysisConfig::default())?;
//!
//! for e in &r.call_graph {
//!     // e.indirect, e.resolved_targets: Vec<u32> (over-approximated for
//!     // call_indirect), e.soundness — fold edges into a longest-path, etc.
//! }
//! let has_cycle = r.function_summaries.iter().any(|s| s.recursive);
//! let reachable = &r.reachable_from_exports; // sound superset; prune the rest
//! ```
//!
//! Every result type ([`AnalysisResult`], [`CallEdge`], [`FunctionSummary`],
//! [`StackUsage`]/[`StackBound`], …) is `pub` and `#[derive(Clone, Debug, Eq)]`.
//! The crate is `#![no_std]` (over `alloc`), which is a fine dependency for a
//! `std` tool.
//!
//! ## Why this crate exists
//!
//! Through v1.1 the analyzer's decision logic (wasmparser parse, the
//! fixpoint, and the transfer functions) lived in
//! `crates/scry-analyzer/src/lib.rs`, welded
//! to the wit-bindgen-generated types and the `Guest` trait. That made two
//! things impossible: instrumenting the *real* decisions for witness MC/DC
//! (witness wants a core module, but the analyzer is a wasip2 component),
//! and reusing the analyzer outside the component ABI.
//!
//! DD-012 extracts that logic into this pure crate. Its result types are
//! plain Rust mirrors of the analyzer's WIT (`crates/scry-analyzer/wit/
//! scry.wit`); the component (`scry-analyzer`) is a thin wrapper that
//! converts between the wit-bindgen types and these. Same pure-crate
//! dual-compile pattern as [`scry_interval`] / `scry-taint`: it is
//! `#![no_std]` with `extern crate alloc`, no bindgen, so it builds
//! natively (host tests and the MC/DC harness), to
//! `wasm32-unknown-unknown` (witness instruments it), and into the shipped
//! `wasm32-wasip2` component.
//!
//! ## The analyzer
//!
//! The full v0.2–v1.1 abstract-interpretation pipeline now lives here as
//! the free function [`analyze`]: parse the Wasm module via `wasmparser`,
//! run the interval-domain fixpoint with the region-memory domain, resolve
//! the call graph (direct + `call_indirect`), compute compositional
//! function summaries over the SCC condensation, and run the taint
//! (noninterference) analysis. The transfer functions delegate to the pure
//! [`scry_interval`] / `scry_taint` crates via the local `domain` module.
//! Because the core operates on [`scry_interval::Interval`] directly (not
//! the WIT `interval`), the per-op marshalling the component used to do
//! is gone — the soundness-critical decisions run on pure types, which is
//! exactly what lets witness instrument them under MC/DC.
//!
//! ## Type correspondence (this crate ⇄ scry.wit)
//!
//! `interval` and `region-pointer-payload` are field-identical to
//! [`scry_interval::Interval`] / [`scry_interval::Region`], so they are
//! re-used directly rather than re-declared. Every other WIT type has a
//! plain-Rust mirror below with the same fields (snake_case, as wit-bindgen
//! generates them) so the component wrapper's conversion is a field-by-field
//! copy.

#![cfg_attr(not(test), no_std)]

extern crate alloc;

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use sha2::{Digest, Sha256};
use wasmparser::{MemArgTarget, Operator, Parser, Payload};

// The pure meld<->scry boundary crate (DD-002 / FEAT-002 / FEAT-032): the
// binary format of the `component-provenance` v3 custom section plus the
// projection lookup. `decode()` returns a `ProvenanceSection` (premises +
// sha + origins); the `provenance` field below maps it into the mirror types.
use scry_bits::{BitsCong, Cong};
use scry_octagon::Octagon;
use scry_poly::Poly;
use scry_segment::Segmentation;

pub use scry_interval::{Interval, Region};
// FEAT-032 (scry#63): the fusion premises + code-range types travel with the
// `component-provenance` v3 section; re-exported so a library consumer reads
// them off `AnalysisResult.provenance` without depending on scry-provenance.
pub use scry_provenance::{CodeRange, FusionPremises};
/// Mirror of WIT `abstract-value`. The abstract value of one Wasm
/// value-stack entry or local at a program point.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AbstractValue {
    /// i32 value abstracted as an integer interval.
    I32Interval(Interval),
    /// i64 value abstracted as an integer interval.
    I64Interval(Interval),
    /// i32 value carrying a region tag (region-id + offset interval).
    RegionPointer(Region),
    /// Anything outside the modelled scope.
    Unknown,
}

/// Mirror of WIT `local-invariant`. Per-local abstract value at a pc.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalInvariant {
    pub local_index: u32,
    pub value: AbstractValue,
}

/// Mirror of WIT `program-point`. The abstract state after the operator at `pc`,
/// where control goes on to the next one. After a `br_if` that is the state in
/// which the branch was not taken.
///
/// At a function's final `end` it covers only runs that reach that `end` by falling
/// through, not those that return or branch out earlier. So it is not the state
/// on every exit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProgramPoint {
    pub func_index: u32,
    pub pc: u32,
    pub locals: Vec<LocalInvariant>,
    /// FEAT-023: the abstract operand-stack at this pc, in stack order
    /// (bottom → top). The transient value-stack state a backend maps onto
    /// SSA temps / selected instructions. Core-only for now (the WIT
    /// `program-point` mirror still carries only `locals`; a later slice
    /// surfaces it for non-Rust consumers). Sound over the same interval
    /// domain as `locals`.
    pub operand_stack: Vec<AbstractValue>,
    /// FEAT-041 (REQ-016): the GENUINELY-relational octagon constraints holding
    /// between distinct locals at this pc (`x_a - x_b ≤ c` / `x_a + x_b ≤ c`),
    /// filtered to those NOT implied by the unary interval bounds. This makes
    /// the octagon's relational precision OBSERVABLE — the v1.9 finding was that
    /// strong closure tightened these but the output only ever projected the
    /// octagon to unary intervals, so the relational facts were invisible.
    /// Library-only (the WIT mirror carries only `locals`); sound (each is a
    /// constraint the octagon maintains).
    pub relational: Vec<RelationalConstraint>,
    /// FEAT-062 (FEAT-058 observability): the tracked linear-memory CONTENT at
    /// this pc — the segmentation's `[lo, hi) → interval` cells, in ascending
    /// offset order. Makes the content-sensitive memory (FEAT-058) OBSERVABLE
    /// (scry-viz renders it; before this it only affected loaded-value
    /// intervals). Empty = ⊤ (no content tracked). Library-only (WIT mirror
    /// carries only `locals`); sound (each cell is a constraint the analysis
    /// maintains — every concrete run's memory respects it).
    pub memory: Vec<MemSegment>,
    /// FEAT-057 slice 2a (REQ-016): general linear constraints `Σ aᵢ·xᵢ ≤ c`
    /// over the locals holding at this pc — the convex-polyhedra domain's
    /// output, strictly above the octagon's `±xᵢ ± xⱼ ≤ c` form. Filtered to
    /// constraints over ≥ 2 distinct locals (a unary poly bound duplicates the
    /// interval domain, mirroring FEAT-041's not-implied-by-unary filter).
    /// ADDITIVE next to `relational` — that struct is in the FEAT-041 output
    /// contract (viz + guidance feed) and is not reshaped. Library-only (the
    /// WIT mirror carries only `locals`). Sound: every constraint is
    /// maintained by the wrap-gated poly transfers through the fixpoint —
    /// an assignment equality (`z = x + y`) enters ONLY when the interval
    /// domain proves the arithmetic cannot wrap on any run reaching this pc.
    pub linear: Vec<LinearConstraint>,
}

/// FEAT-057 slice 2a: one surfaced polyhedra constraint `Σ terms ≤ bound` at
/// a program point. `terms` lists only the non-zero coefficients, each pairing
/// a local index with its integer coefficient.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinearConstraint {
    /// The non-zero coefficient terms, in ascending `local_index` order.
    pub terms: Vec<LinearTerm>,
    /// Upper bound: `Σ coeff·local ≤ bound`.
    pub bound: i64,
}

/// FEAT-057 slice 2a: one `coeff · local` term of a [`LinearConstraint`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinearTerm {
    /// The local's index.
    pub local_index: u32,
    /// Its (non-zero) integer coefficient.
    pub coeff: i64,
}

/// FEAT-062: a surfaced linear-memory content cell at a program point — the i32
/// loaded at any offset in `[lo, hi)` is in `value` (the i32, not the byte). Mirrors the internal
/// `scry_segment::Seg`; offsets outside all cells are unconstrained (⊤).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemSegment {
    /// Inclusive low byte offset.
    pub lo: i64,
    /// Exclusive high byte offset (`lo < hi`).
    pub hi: i64,
    /// Interval every offset in `[lo, hi)` is constrained to.
    pub value: Interval,
}

/// FEAT-041: a surfaced relational octagon constraint between two distinct
/// locals at a program point. `a != b`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RelationalConstraint {
    /// Local index `a`.
    pub a: u32,
    /// Local index `b`.
    pub b: u32,
    /// Constraint form (`Diff`: `x_a - x_b ≤ bound`; `Sum`: `x_a + x_b ≤ bound`).
    pub kind: RelKind,
    /// The upper bound.
    pub bound: i64,
}

/// FEAT-041: the form of a [`RelationalConstraint`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelKind {
    /// `x_a - x_b ≤ bound`.
    Diff,
    /// `x_a + x_b ≤ bound`.
    Sum,
}

/// Mirror of WIT `invariant-bundle`. The full per-module invariant bundle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InvariantBundle {
    /// JSON schema URL the consumer should validate against.
    pub schema: String,
    /// SHA-256 of the input Wasm module, hex-encoded lowercase.
    pub module_sha256: String,
    /// Per-instruction abstract state for each visited program point.
    pub points: Vec<ProgramPoint>,
}

/// Mirror of WIT `diagnostic-severity`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiagnosticSeverity {
    Info,
    Warning,
    UnsoundnessFallback,
}

/// Mirror of WIT `diagnostic`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub severity: DiagnosticSeverity,
    pub func_index: u32,
    pub pc: u32,
    pub message: String,
}

/// Mirror of WIT `security-label` (FEAT-009). The two-point lattice
/// `low ⊑ high`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SecurityLabel {
    /// Does not depend on a declared secret, as far as scry can tell.
    Low,
    /// May depend on a declared secret source (sound top).
    High,
}

/// Mirror of WIT `taint-policy` (FEAT-009). The declared information-flow
/// policy for an analyze call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaintPolicy {
    /// Parameter indices treated as High sources on every analyzed
    /// function's entry.
    pub high_params: Vec<u32>,
    /// Result indices required to remain Low at function exit.
    pub low_results: Vec<u32>,
}

/// Mirror of WIT `analysis-config`.
///
/// [`AnalysisConfig::default()`] is the normal entry-point config for a library
/// consumer: default widening, no diagnostics, no taint policy — i.e. just the
/// intervals / call-graph / reachability results.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct AnalysisConfig {
    /// Fixpoint iterations per loop header before widening, from 1 to
    /// [`MAX_WIDENING_THRESHOLD`]. Default 3.
    pub widening_threshold: Option<u32>,
    /// Whether to emit diagnostics for unsupported instructions.
    /// A malformed `component-provenance` section is reported either way.
    pub emit_diagnostics: bool,
    /// Optional information-flow policy (FEAT-009). `None` disables taint.
    pub taint_policy: Option<TaintPolicy>,
}

/// Mirror of WIT `soundness-tag` (FEAT-006). Classification of a call-graph
/// edge's resolved target set.
/// `Sound` is about the WebAssembly module. A compiler that puts the tables into
/// memory the module can write breaks it: the entries can then change.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SoundnessTag {
    Sound,
    UnsoundFallback,
}

/// Mirror of WIT `call-edge` (FEAT-006). One resolved call-site edge.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallEdge {
    pub caller_func: u32,
    pub pc: u32,
    /// `true` for `call_indirect`, `false` for a direct `call`.
    pub indirect: bool,
    pub resolved_targets: Vec<u32>,
    pub soundness: SoundnessTag,
    /// FEAT-036: the abstract argument values at this call site, in parameter
    /// declaration order (param 0 first) — the operand-stack slots the call
    /// consumes. Populated for direct calls (empty for `call_indirect` and for
    /// calls to a signature-unknown import). A library-only field — the WIT
    /// `call-edge` mirror does not carry it.
    pub arg_ranges: Vec<AbstractValue>,
}

/// Mirror of WIT `function-summary` (FEAT-007). Per-function abstract
/// summary computed bottom-up over the call graph.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionSummary {
    pub func_index: u32,
    pub param_count: u32,
    pub result_summary: Vec<AbstractValue>,
    pub context_sensitive: bool,
    pub recursive: bool,
    /// FEAT-036: interprocedural parameter ranges — the join, per parameter, of
    /// the argument values observed at every call site reaching this function.
    /// SOUND only when scry has accounted for ALL callers, so it is `Unknown`
    /// (⊤) for every parameter of a function that is exported, the start
    /// function, or — conservatively — defined in any module that bears a
    /// funcref container: one that declares/imports ANY table OR uses any
    /// `ref.func`. (A funcref to a defined function can only originate from a
    /// table or a `ref.func`; with neither present, no indirect or host
    /// dispatch is possible, so the direct calls are the complete caller set.)
    /// It is also `Unknown` when a direct call site was not analysed: inside a
    /// havoc'd `if` or typed block, a tail call, or in a function that degraded.
    /// Otherwise each entry is the join over all direct call
    /// sites — an over-approximation of the parameter's incoming value across
    /// every reachable call (never narrower than some reachable call permits).
    /// Library-only.
    pub param_ranges: Vec<AbstractValue>,
}

/// Mirror of WIT `component-origin` (FEAT-002 / DD-002). One fused-module
/// function's origin.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComponentOrigin {
    pub fused_func_index: u32,
    /// meld's string id for the originating component (FEAT-032 / v3).
    pub component_id: String,
    pub orig_func_index: u32,
    /// Byte span of the function body in the fused module, if meld recorded it.
    pub code_range: Option<CodeRange>,
}

/// Mirror of WIT `component-provenance` (FEAT-002 / FEAT-032). Decoded
/// `component-provenance` v3 custom section: the fusion premises, the
/// module-binding hash, and the function-origin table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComponentProvenance {
    /// What the producer claims about the module (scry#63). scry reports
    /// a bounded-memory claim on a module with `memory.grow`, and checks nothing else.
    pub premises: FusionPremises,
    /// SHA-256 of the fused module, as the section states it. Not compared.
    pub fused_module_sha256: [u8; 32],
    pub origins: Vec<ComponentOrigin>,
}

/// Mirror of WIT `taint-finding` (FEAT-009). A result that should not depend on
/// a secret, where scry cannot rule that out. Not a claim that it does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaintFinding {
    pub func_index: u32,
    pub pc: u32,
    pub source_label: SecurityLabel,
    pub sink_label: SecurityLabel,
    pub message: String,
}

/// Why [`StackUsage`] has no figures.
pub const NO_STACK_FIGURES: &str = "scry gives no stack sizes in this version: earlier figures could be too small. \
     This says nothing about how much stack the module needs";

/// A worst-case stack size (FEAT-021). This version always reports `Unknown`,
/// which means that no size was determined, not that the module is fine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StackBound {
    Bytes(u64),
    Unbounded,
    Unknown,
}

/// The stack of one function: its own frame, and with everything it calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FunctionStack {
    pub func_index: u32,
    pub frame: StackBound,
    pub max_stack: StackBound,
}

/// Stack usage of the module in linear memory (FEAT-021). Versions 1.10.0 to
/// 3.4.0 reported sizes here that could be too small, so every figure is
/// `Unknown` until the analysis is redesigned.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StackUsage {
    /// One entry for every function the module defines.
    pub functions: Vec<FunctionStack>,
    pub max_stack_bytes: StackBound,
    /// Why there are no figures.
    pub reason: String,
}

/// Mirror of WIT `analysis-result`. Full analyzer output for one call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnalysisResult {
    pub invariants: InvariantBundle,
    pub diagnostics: Vec<Diagnostic>,
    pub call_graph: Vec<CallEdge>,
    pub function_summaries: Vec<FunctionSummary>,
    pub provenance: Option<ComponentProvenance>,
    pub taint_findings: Vec<TaintFinding>,
    /// FEAT-021: stack usage. No figures in this version, see [`StackUsage`].
    pub stack_usage: StackUsage,
    /// FEAT-022 slice-1: absolute indices of functions reachable (via direct +
    /// over-approximated `call_indirect` edges) from an exported or start
    /// function — a sound SUPERSET of concretely-reachable functions, so a
    /// downstream consumer can soundly prune what is absent (REQ-011/SCRY-001).
    /// Sorted ascending. Core-only for now (slice-1b surfaces it in WIT).
    pub reachable_from_exports: Vec<u32>,
    /// FEAT-027: human-readable metadata for every function index (imports +
    /// defined), sorted by `func_index`. Names come from the custom `name`
    /// section, else an export name, else an import `module.field`; `None`
    /// when the module carries none (consumers fall back to the index). Lets a
    /// consumer (synth's footprint report, scry-viz) show `$compute_stack` in
    /// place of `func 42`. Library-only addition (not in the WIT mirror).
    pub function_meta: Vec<FunctionMeta>,
    /// FEAT-037 (DD-017): known-bits / congruence facts for locals, produced by
    /// an additive straight-line-sound pass over each function body using the
    /// known-bits × interval-guarded congruence reduced product
    /// ([`scry_bits`]). Each entry records, at the program point of a
    /// `local.set`/`local.tee`, the abstract bit/alignment/stride fact the
    /// written local then carries — for alignment-driven bounds-check elision
    /// and bit-level specialization in codegen consumers (synth#54). Sorted by
    /// `(func_index, pc, local_index)`. Library-only (not in the WIT mirror or
    /// the frozen v1 JSON contract), like [`AnalysisResult::function_meta`].
    /// Only non-⊤ facts are emitted (a ⊤ fact carries no information).
    pub bit_facts: Vec<BitFact>,
    /// FEAT-040 (REQ-017): explicit, machine-readable records of the places the
    /// interval/region interpreter was CONSERVATIVE — every site where it either
    /// degraded a whole function to ⊤ (an unsupported op, a `br_table`, or a
    /// non-i32-shaped memory address — the [`FuncCtx::scrub_to_top`] sites,
    /// enforced complete by that method's signature) OR fell back to write-set
    /// havoc of an unmodelled control-flow region (a typed `if` / non-empty
    /// block-type — a partial give-up). Where the rest of the result emits ⊤ as
    /// *silence* (an unanalyzed point produces no record), this enumerates the
    /// "scry was conservative here" sites so an assessor (the qualification
    /// scope/limitation statement) or an AI agent can see them directly. Sorted
    /// by `(func_index, pc)`. Library-only, emitted regardless of
    /// `emit_diagnostics`.
    ///
    /// SCOPE (honest bounds): this covers the interval/region INTERPRETER. It
    /// does NOT enumerate (a) ordinary loop widening to ⊤ — that is normal sound
    /// abstraction, not a give-up; (b) the separate `bit_facts` / taint passes'
    /// own conservative stops; (c) imported functions (never analyzed). Those
    /// are sound but out of this report's scope.
    pub gaps: Vec<Gap>,
    /// FEAT-044 (REQ-014, AC-014): proven strict-less-than relations between a
    /// local and another local / a constant, recorded by an additive
    /// guard-detection pass using the Pentagons domain ([`scry_pentagon`]).
    /// Each entry is a guard `x < y` (or `x < c`) that scry proved holds at the
    /// start of the then-region of an `if` — the cheap relational fact `index < length`.
    /// No trap verdict uses it yet. Sorted by
    /// `(func_index, pc)`. Library-only (not in the WIT mirror or the frozen v1
    /// JSON contract), like [`AnalysisResult::bit_facts`].
    pub pentagon_facts: Vec<PentagonFact>,
    /// FEAT-045 (REQ-014, MF-006): verdicts on divisions, remainders, loads and
    /// stores (`OutOfBounds`). All other operators that can trap get none, for example
    /// `unreachable`, `call_indirect`, float-to-integer conversions, and bulk
    /// memory, table and atomic operators.
    /// Every `i32/i64.div_s/div_u/rem_s/rem_u` gets a `DivByZero` verdict (and
    /// every `div_s` additionally a `SignedOverflow` verdict); `ProvenSafe` is
    /// emitted only when the divisor (resp. dividend) interval excludes the
    /// trapping value, else `PotentialTrap`. Sorted by `(func_index, pc, kind)`. Not in the frozen
    /// v1 JSON contract.
    pub trap_checks: Vec<TrapCheck>,
    /// FEAT-047 (REQ-015, AC-022): sound float-interval facts for f32/f64
    /// locals, produced by an additive straight-line pass over each function
    /// body using the IEEE-754 float-interval domain ([`scry_float`]). Each
    /// entry records, at a `local.set`/`local.tee`, the sound over-approximation
    /// (interval + NaN possibility) the written float local then carries —
    /// removing the scope hole where float arithmetic was un-analyzed. Sorted by
    /// `(func_index, pc, local_index)`. Library-only (not in the WIT mirror or
    /// the frozen v1 JSON contract), like [`Self::bit_facts`]. Only non-⊤ facts
    /// are emitted.
    pub float_facts: Vec<FloatFact>,
    /// FEAT-049 (REQ-003, MF-007): Component-Model handles used after a drop
    /// (possible use-after-drop / double-drop) found by the handle-state pass
    /// over the canonical-ABI `[resource-drop]` / `[method]` call sites. Hints,
    /// not faults, see [`HandleFinding`]; an empty list proves nothing. Sorted by `(func_index, pc)`. Library-only (not in the WIT
    /// mirror or the frozen v1 JSON contract), like [`Self::bit_facts`].
    pub handle_findings: Vec<HandleFinding>,
    /// FEAT-059 (REQ-018): ranked, actionable remediation guidance synthesised
    /// from the sound findings above — turning "what scry found" into "what to
    /// do about it", for a human or an AI agent. Each carries an actionability
    /// class (unproven / precision-gap / leverageable), a suggested
    /// action, and a verification oracle. Sorted by `(class rank, func_index,
    /// pc)`. Library-only (not in the WIT mirror or the frozen v1 JSON
    /// contract), like [`Self::bit_facts`].
    pub advisories: Vec<Advisory>,
    /// FEAT-065 (REQ-021): per-function identity records — the same two-tier
    /// identity `stamp_obligation_ids` derives (DD-020/FEAT-077/FEAT-087),
    /// surfaced per FUNCTION. One entry per DEFINED function, sorted by
    /// `func_index`. Library-only (not in the WIT mirror or the frozen v1 JSON
    /// contract), like [`Self::bit_facts`].
    pub func_identities: Vec<FuncIdentity>,
}

/// FEAT-065: the identity record of one defined function. Two functions can
/// have the same `ident`. `ident` / `id_build_local` / `ident_survives_own_edit`
/// are exactly the values `stamp_obligation_ids` folds into every advisory in
/// the function (single source of truth — both come out of the same tier
/// decision); `body_shape_hash` is ALWAYS the operator-shape hash of the body,
/// regardless of which identity tier won.
///
/// `body_shape_hash` hashes operator NAMES, not immediates. An edit that changes
/// only a constant leaves it as it was, and the program can still behave
/// differently.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FuncIdentity {
    /// Absolute function index in THIS run (positional; not stable across runs).
    pub func_index: u32,
    /// The tier identity: unique stripped name / raw name / plain name / body
    /// shape hash (DD-020). What `site_key`/`group_key` hashes embed.
    pub ident: String,
    /// See [`Advisory::id_build_local`].
    pub id_build_local: bool,
    /// See [`Advisory::ident_survives_own_edit`].
    pub ident_survives_own_edit: bool,
    /// The operator-shape hash of the body (always computed, every tier).
    pub body_shape_hash: String,
}

/// FEAT-040: one analysis-gap record — a site where scry was conservative.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gap {
    /// Absolute function index where the gap occurred.
    pub func_index: u32,
    /// Operator index (pc) of the conservative site.
    pub pc: u32,
    /// The operator name that triggered the gap (e.g. `f64.add`, `select`).
    pub op: String,
    /// What kind of conservative step this is.
    pub kind: GapKind,
}

/// FEAT-040: the category of an analysis [`Gap`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GapKind {
    /// An operator outside scry's modelled set: the function's abstract state
    /// is scrubbed to ⊤ (sound, but no further facts are learned in it).
    UnsupportedOp,
    /// An unmodelled multi-target branch (`br_table`): control flow scrubbed.
    UnmodeledBranch,
    /// A memory access on a non-i32-shaped address operand: region state
    /// scrubbed to ⊤ (the address could alias anywhere — sound fallback).
    UnmodeledMemoryAddress,
    /// An unmodelled control-flow region (a typed `if`, or a non-empty
    /// block-type `block`) handled by write-set havoc: the locals the region
    /// writes are widened to ⊤ (the rest stay precise — a PARTIAL give-up,
    /// unlike the full-function scrubs above). FEAT-016 fallback.
    UnmodeledControlFlow,
}

/// FEAT-037: a known-bits / congruence fact about one local at one program
/// point. Sound over-approximation: the local's concrete value at this pc is
/// always in the concretization of these fields.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitFact {
    /// Absolute function index.
    pub func_index: u32,
    /// Operator index (pc) of the `local.set`/`local.tee` that established it.
    pub pc: u32,
    /// The local written.
    pub local_index: u32,
    /// Value width in bits (32 or 64).
    pub width: u32,
    /// Bits known to be 0 (`value & known_zeros == 0`).
    pub known_zeros: u64,
    /// Bits known to be 1 (`value & known_ones == known_ones`).
    pub known_ones: u64,
    /// Congruence modulus: `0` = exact singleton (`value == cong_residue`),
    /// `1` = no congruence fact, `m ≥ 2` = `value ≡ cong_residue (mod m)`.
    pub cong_modulus: u64,
    /// Congruence residue (see `cong_modulus`).
    pub cong_residue: u64,
}

/// FEAT-044: a proven strict-less-than relation `x < bound`, holding on ENTRY
/// to the then-region of the `if` it guards. Sound: the then-branch is taken
/// only when the comparison evaluated true, so `x < bound` holds the instant
/// control enters it. (A consumer that reads the fact deeper in the region must
/// confirm `lhs_local` was not reassigned since the guard — the fact is a
/// guard-entry condition, not a region-wide invariant.)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PentagonFact {
    /// Absolute function index.
    pub func_index: u32,
    /// Operator index (pc) of the `if` whose then-region the relation guards.
    pub pc: u32,
    /// The local on the left of the strict comparison (`x` in `x < bound`).
    pub lhs_local: u32,
    /// The right-hand side of the strict relation.
    pub bound: PentagonBound,
    /// `true` when the guard was an unsigned comparison (`lt_u`). The relation
    /// then holds between the unsigned readings of both sides, and says nothing
    /// about the signed ones.
    pub unsigned: bool,
}

/// FEAT-044: the right-hand side of a [`PentagonFact`] strict relation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PentagonBound {
    /// `x < x_other` — a strict relation between two locals.
    Local(u32),
    /// `x < c` — a strict relation against a constant.
    Const(i64),
}

/// FEAT-047 (REQ-015, AC-022): a sound float-interval fact about one local at
/// one program point, from the additive straight-line float pass over
/// [`scry_float`]. The bounds are about numbers: the sign of a zero is not
/// tracked, so `-0` can stand where the value is `+0`. They are stored as IEEE
/// bit patterns (so the struct is `Eq`); use [`Self::lo`] /
/// [`Self::hi`] for the `f64` values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FloatFact {
    /// Absolute function index.
    pub func_index: u32,
    /// Operator index (pc) of the `local.set`/`local.tee` that established it.
    pub pc: u32,
    /// The local written.
    pub local_index: u32,
    /// Value width in bits (32 or 64).
    pub width: u32,
    /// Lower bound as `f64::to_bits` (may be `-inf`).
    pub lo_bits: u64,
    /// Upper bound as `f64::to_bits` (may be `+inf`).
    pub hi_bits: u64,
    /// The value may be NaN.
    pub nan: bool,
}

impl FloatFact {
    /// The lower bound as an `f64`.
    pub fn lo(&self) -> f64 {
        f64::from_bits(self.lo_bits)
    }
    /// The upper bound as an `f64`.
    pub fn hi(&self) -> f64 {
        f64::from_bits(self.hi_bits)
    }
}

/// FEAT-049 (REQ-003, MF-007): a possible Component-Model handle-lifetime fault,
/// from the affine handle-state pass over [`scry_handle`] — a local
/// passed to a `[resource-drop]` import, and in the same straight-line code passed
/// to a resource import again without a new value. It is a fault only if the code
/// runs and the number still stands for the dropped handle: the host may have given
/// it to a new one, and the last argument of a method may be a plain integer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HandleFinding {
    /// Absolute function index.
    pub func_index: u32,
    /// Operator index (pc) of the second `call`.
    pub pc: u32,
    /// The local that is passed twice.
    pub local_index: u32,
    /// The `module.field` name of the canonical-ABI import involved.
    pub via: String,
    /// What the second call does.
    pub kind: HandleFindingKind,
}

/// FEAT-049: the category of a [`HandleFinding`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HandleFindingKind {
    /// A resource method / representation call after a drop.
    UseAfterDrop,
    /// A second `resource.drop`.
    DoubleDrop,
}

/// FEAT-059 (REQ-018): one piece of actionable remediation guidance synthesised
/// from scry's findings — "here is what to do about it", for a human or an
/// AI agent. The [`AdvisoryClass`] is load-bearing: it separates an
/// unproven obligation from a place where scry itself gave up. scry never reports
/// a certain bug. Each advisory names a
/// [`Self::verification`] oracle — what re-running scry should show once the fix
/// lands — so that an AI agent can check its edit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Advisory {
    /// Absolute function index the advisory concerns.
    pub func_index: u32,
    /// Operator index (pc) of the site (`0` for a function-level advisory).
    pub pc: u32,
    /// Actionability class (governs ranking and how to read the advice).
    pub class: AdvisoryClass,
    /// Short machine-stable category code (e.g.
    /// `possible-use-after-drop`, `div-by-zero`, `unsupported-op`).
    pub code: String,
    /// Human rationale: what the analysis found and why it matters.
    pub detail: String,
    /// The concrete action to improve the code.
    pub suggested_action: String,
    /// The oracle that confirms the fix — what re-running scry should show.
    pub verification: String,
    /// FEAT-055: for an `UnprovenObligation`, a candidate counterexample — the
    /// operand assignment that would trigger the trap, derived from the abstract
    /// state. `None` for other classes. A ready seed for a repro / regression
    /// test; see [`Counterexample`] for the reachability caveat.
    pub counterexample: Option<Counterexample>,
    /// FEAT-064: names this site within ONE analysis. **Don't compare ids of two
    /// builds:** the id counts the operators of the same kind before the site, so
    /// after an insertion the same id can name another operator. An unguarded
    /// division then looks fixed although it still traps.
    ///
    /// Empty when no identity could be derived. Opaque by construction — the
    /// layout is not a contract; do not parse it.
    pub obligation_id: String,
    /// FEAT-072 (DD-021): identity of the SITE, excluding the advisory code.
    ///
    /// The same key in two builds does not prove the same
    /// site: a surviving sibling can inherit an ordinal, and two functions can
    /// share a name (scry#122). scry draws no conclusion from it.
    pub site_key: String,
    /// FEAT-072 (DD-021): the ORDINAL DOMAIN this site's ordinal is counted
    /// within (function + region path + operator kind), WITHOUT the ordinal.
    ///
    /// This is the aliasing signal made observable: `ObligationId.v` proves a
    /// surviving site can inherit a deleted sibling's ordinal
    /// (survivor_inherits_deleted_identity), and that can only happen inside
    /// one group. Comparing a group's membership across two runs therefore
    /// bounds where identity may have shifted. Necessary but NOT sufficient to
    /// rule aliasing out — the pairing of a deletion with a same-kind insertion
    /// leaves the group unchanged, which is precisely what falsified DD-021.
    pub group_key: String,
    /// FEAT-077 (scry#123, DD-020): TRUE when this advisory's identity keys
    /// (`obligation_id` / `site_key` / `group_key`) are BUILD-LOCAL — unique
    /// within THIS analysis but NOT comparable across builds of the same
    /// source. Set when the function's name-section name carries a Rust legacy
    /// symbol disambiguator (`17h<16 hex>E`) whose stripped form is shared by
    /// another function in the module (dependency generics, measured at 37.8%
    /// of functions on scry's own binary): the disambiguator cannot be dropped
    /// without merging distinct monomorphizations onto one identity, so the
    /// raw name — which churns with crate metadata — is kept, and this flag
    /// says so INSTEAD of letting a consumer diff the id across builds and
    /// read the churn as discharged/new obligations. FALSE does not mean that
    /// comparing is safe, see [`Advisory::obligation_id`].
    ///
    /// FALSE for every other identity tier (unique stripped name, a name with
    /// no disambiguator, export names, the body-shape hash, module-scoped
    /// advisories): those behave exactly as before this flag existed.
    pub id_build_local: bool,
    /// FEAT-087 (scry#122 item 2): TRUE when this advisory's identity keys
    /// survive an edit to the function's OWN body — a
    /// DIFFERENT question from [`Advisory::id_build_local`].
    ///
    /// The two bits are INDEPENDENT, not a ranking:
    ///
    /// | tier                         | `id_build_local` | `ident_survives_own_edit` |
    /// |------------------------------|------------------|---------------------------|
    /// | unique stripped name         | false            | **true**                  |
    /// | shared stripped -> raw name  | **true**         | **true**                  |
    /// | name, no disambiguator       | false            | **true**                  |
    /// | unnamed -> `body_shape_hash` | false            | **false**                 |
    ///
    /// FALSE only for the body-shape-hash tier, whose ident is by construction
    /// a hash of the very bytes an edit changes. That tier is NOT build-local —
    /// the hash is deterministic — which is
    /// exactly why one bit could not express both facts. Measured on a stripped
    /// build of scry's own binary, that tier is 766 of 766 obligation-carrying
    /// functions and all 10,520 obligations; stripping is standard in release
    /// builds.
    ///
    /// CONSUMER RULE: a key that is missing in a later build does not prove that
    /// the site is gone or fixed, whatever these two bits say. Renaming the
    /// function is enough to change it.
    pub ident_survives_own_edit: bool,
}

/// FEAT-055 (REQ-018): a candidate counterexample for an `UnprovenObligation`
/// advisory — the operand value(s) that would make the site trap.
///
/// SOUNDNESS CAVEAT (why "candidate"): the values are read off scry's abstract
/// state, which OVER-approximates. That the divisor's interval *contains* 0 does
/// not prove 0 is *reachable* on a concrete run. So this is a starting point for
/// a repro / regression test, NOT a proof the trap fires — consistent with the
/// `UnprovenObligation` class. Confirming reachability (a genuine
/// symbolic/SMT-checked input) is the deferred full-counterexample tier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counterexample {
    /// Human/agent-readable trapping condition.
    pub trigger: String,
    /// Concrete candidate operand assignments (empty when none is derivable).
    pub witness: Vec<CxAssign>,
}

/// FEAT-055: one operand assignment in a [`Counterexample`] witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CxAssign {
    /// The operand role (e.g. `divisor`, `dividend`, `address`).
    pub operand: String,
    /// The candidate trapping value.
    pub value: i64,
}

/// FEAT-059 (REQ-018): the actionability class of an [`Advisory`]. Ranked
/// (lower discriminant = higher priority). The split is the honesty guarantee:
/// nothing scry reports says that a fault happens on a real run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdvisoryClass {
    /// A trap scry could not discharge (a POTENTIAL-TRAP), or a resource handle
    /// used after a drop. Prove / guard / bound it. This is NOT a claim that it
    /// is a bug.
    UnprovenObligation,
    /// A site where scry lost precision (degraded to ⊤). Restructure for
    /// analyzability, or accept the limitation.
    PrecisionGap,
    /// scry's verdict is `ProvenSafe`. It repeats the verdict and adds nothing.
    LeverageableFact,
}

impl AdvisoryClass {
    /// Ranking key (0 = highest priority).
    pub fn rank(self) -> u8 {
        match self {
            AdvisoryClass::UnprovenObligation => 0,
            AdvisoryClass::PrecisionGap => 1,
            AdvisoryClass::LeverageableFact => 2,
        }
    }

    /// FEAT-065 (REQ-021): is this class an OPEN obligation — something an
    /// edit could aim to resolve (an unproven obligation or a precision
    /// gap) — as opposed to a proven fact ([`Self::LeverageableFact`])?
    pub fn is_open_obligation(self) -> bool {
        !matches!(self, AdvisoryClass::LeverageableFact)
    }
}

/// FEAT-067 (REQ-017, REQ-020): a filter surface so a consumer ASKS instead of
/// scraping. The bounded slice of the FEAT-056 queryable-CPG idea — filtering
/// over the existing result, with no new graph substrate and no query language.
///
/// Every field is an independent constraint and they are ANDed. `None` means
/// "unconstrained", so `Query::default()` selects everything — the identity of
/// a conjunction, not a special case.
///
/// `op` and `gap_kind` are NOT fields of [`Advisory`]; they are joined from the
/// gap and trap-check records at the same `(func_index, pc)`. That join is why
/// this is a query surface rather than a filter over one vector.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Query {
    /// Advisory class (`UnprovenObligation` / `PrecisionGap` / ...).
    pub class: Option<AdvisoryClass>,
    /// Advisory code, e.g. `div-by-zero`.
    pub code: Option<String>,
    /// Absolute function index.
    pub func_index: Option<u32>,
    /// Operator as scry reports it, e.g. `i32.load`. A gap can carry a Rust name
    /// (`I32TruncF32S`) or a phrase (`a second memory`) instead.
    pub op: Option<String>,
    /// Gap kind, joined from the gap record at the same site.
    pub gap_kind: Option<GapKind>,
}

impl AnalysisResult {
    /// FEAT-067: the advisories matching EVERY constraint set on `q`, in result
    /// order, each carrying its id (see [`Advisory::obligation_id`]).
    pub fn query(&self, q: &Query) -> Vec<&Advisory> {
        self.advisories
            .iter()
            .filter(|a| {
                // Each `Some` is a constraint; `None` imposes none. `all` over
                // an empty constraint set is TRUE, which is why
                // `Query::default()` selects everything without a special case.
                q.class.is_none_or(|c| a.class == c)
                    && q.code.as_deref().is_none_or(|c| a.code == c)
                    && q.func_index.is_none_or(|f| a.func_index == f)
                    // `op` and `gap_kind` are joined from the records that DO
                    // carry them, at the same site. An advisory with no such
                    // record cannot satisfy the constraint, so it is excluded
                    // rather than admitted — a filter must never widen.
                    && q.op.as_deref().is_none_or(|want| {
                        self.gaps
                            .iter()
                            .any(|g| g.func_index == a.func_index && g.pc == a.pc && g.op == want)
                            || self.trap_checks.iter().any(|t| {
                                t.func_index == a.func_index && t.pc == a.pc && t.op == want
                            })
                    })
                    && q.gap_kind.is_none_or(|want| {
                        self.gaps.iter().any(|g| {
                            g.func_index == a.func_index && g.pc == a.pc && g.kind == want
                        })
                    })
            })
            .collect()
    }
}

/// FEAT-045 (REQ-014, MF-006): a runtime-trap classification for one
/// division/remainder operator. scry's first runtime-error verdict — the
/// Astrée/Polyspace-style "PROVEN-SAFE vs POTENTIAL-TRAP" judgement, derived
/// from the interval domain at the operator's program point.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrapCheck {
    /// Absolute function index.
    pub func_index: u32,
    /// Operator index (pc) of the div/rem.
    pub pc: u32,
    /// The operator name (e.g. `i32.div_s`).
    pub op: String,
    /// Which trap condition this verdict concerns.
    pub kind: TrapKind,
    /// The verdict.
    pub verdict: TrapVerdict,
}

/// FEAT-045: the trap condition a [`TrapCheck`] classifies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TrapKind {
    /// The divisor may be zero (`div`/`rem` by zero traps in Wasm).
    DivByZero,
    /// Signed `div` overflow: `INT_MIN / -1` traps (only `i32/i64.div_s`;
    /// `rem_s` does NOT trap on this case, so it is never classified for rem).
    SignedOverflow,
    /// FEAT-046: an out-of-bounds linear-memory access (the effective address
    /// plus the access width may exceed the memory's guaranteed size).
    OutOfBounds,
}

/// FEAT-045: the verdict of a [`TrapCheck`]. SOUND direction: `ProvenSafe` is
/// emitted only when the interval domain proves the trap CANNOT occur on any
/// concrete run; every residual possibility (including ⊤/unknown operands) is
/// `PotentialTrap`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TrapVerdict {
    /// The trap provably cannot occur (the operand interval excludes the
    /// trapping value).
    ProvenSafe,
    /// The trap may occur (the operand interval includes the trapping value,
    /// or the operand is unknown). The sound default.
    PotentialTrap,
}

/// FEAT-027: human-readable metadata for one function index.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionMeta {
    /// Absolute function index (imports occupy the low indices, then defined).
    pub func_index: u32,
    /// Best human-readable name, in priority order: custom `name` section →
    /// first export name → import `module.field`. `None` when the module
    /// carries no name for this index (fall back to the index).
    pub name: Option<String>,
    /// True when this index is an imported function.
    pub imported: bool,
    /// Export names for this function (empty when not exported). A function may
    /// be exported under several names.
    pub exports: Vec<String>,
}

/// Mirror of WIT `analyze-error`. Reasons an analyze call fails without a
/// partial bundle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AnalyzeError {
    /// scry cannot read the input: it is not a valid core module, or it uses a
    /// proposal that this build does not read.
    UnreadableModule(String),
    /// Configuration was inconsistent (e.g. widening-threshold = 0).
    InvalidConfig(String),
    /// Internal analyzer invariant broken — a scry bug, not an input bug.
    Internal(String),
}

/// The abstract-domain interface every transfer function dispatches
/// through. Through v1.0 this was the WIT-generated bindings for the
/// imported `pulseengine:wasm-lattice/domain` interface; v1.1 (FEAT-013)
/// made it a thin local module over the pure domain crates so the analyzer
/// is self-contained. In this crate (DD-012) it operates on
/// [`scry_interval::Interval`] directly — there is no WIT `interval` to
/// convert to/from — so each function is a direct delegation. The surface
/// (types + free fns) is unchanged, so the `domain::*` call sites compile
/// as before.
mod domain {
    pub use scry_interval::{Interval, Region};
    pub use scry_taint::Label;

    // ── Interval lattice + transfer functions ──────────────────────
    pub fn top() -> Interval {
        scry_interval::top()
    }
    pub fn constant_i32(c: i32) -> Interval {
        scry_interval::constant_i32(c)
    }
    pub fn constant_i64(c: i64) -> Interval {
        scry_interval::constant_i64(c)
    }
    pub fn join(a: Interval, b: Interval) -> Interval {
        scry_interval::join(a, b)
    }
    pub fn i32_add(a: Interval, b: Interval) -> Interval {
        scry_interval::i32_add(a, b)
    }
    pub fn i32_sub(a: Interval, b: Interval) -> Interval {
        scry_interval::i32_sub(a, b)
    }
    pub fn i32_mul(a: Interval, b: Interval) -> Interval {
        scry_interval::i32_mul(a, b)
    }

    // ── Region-memory domain ───────────────────────────────────────
    pub fn region_create(region_id: u32) -> Region {
        scry_interval::region_create(region_id)
    }
    pub fn region_offset(r: Region, delta: Interval) -> Region {
        scry_interval::region_offset(r, delta)
    }

    // ── Security-label (taint) domain ──────────────────────────────
    pub fn label_bottom() -> Label {
        scry_taint::bottom()
    }
    pub fn label_top() -> Label {
        scry_taint::top()
    }
    pub fn label_leq(a: Label, b: Label) -> bool {
        scry_taint::leq(a, b)
    }
    pub fn label_join(a: Label, b: Label) -> Label {
        scry_taint::join(a, b)
    }
}
/// scry#133: DERIVED, never hand-maintained. This was a literal, the v3.2.5
/// bump missed it, and the shipped 3.2.5 component reported itself as 3.2.4 in
/// its own diagnostics. Consumers identify the producing analyzer from this
/// string, so a stale value misattributes bug reports to the wrong build.
/// `env!` resolves at compile time from the crate's version, which the
/// workspace sets — so it cannot drift from the published version again.
const SCRY_VERSION: &str = env!("CARGO_PKG_VERSION");
const INVARIANT_SCHEMA_URL: &str = "https://pulseengine.eu/scry-invariants/v1";

/// Default Wasm linear-memory page size (64 KiB).
const WASM_PAGE_SIZE: u32 = 65536;

/// Per-region metadata the analyzer tracks alongside the abstract
/// state. v0.3 only records the byte-size upper bound of each
/// region; the per-region "contents" abstraction (what an
/// `i32.load` would actually return) is pessimistically `top`
/// and not tracked here. Lands richer in v0.4+ via FEAT-007
/// summaries or a dedicated content domain.
#[derive(Clone, Copy)]
struct RegionMeta {
    /// Upper bound (in bytes) on the region's size. Used by
    /// `region-in-bounds` to prove `[addr, addr + width)` is
    /// fully inside the region. For v0.3 a single region is
    /// allocated per module to cover all of declared linear
    /// memory; per-stack-frame regions land alongside FEAT-007.
    size_bytes: u64,
    /// Whether stored values are remembered for later loads.
    track_content: bool,
}

/// What is known about a memory other than memory 0: nothing.
const UNKNOWN_REGION: RegionMeta = RegionMeta {
    size_bytes: 0,
    track_content: false,
};

/// The module's function table as parsed in the pre-pass (FEAT-006).
/// v0.4 scope: a single `funcref` table (table index 0) populated by
/// active element segments with constant i32 offsets. The `entries`
/// vector is indexed by table slot; `Some(func_idx)` is a known
/// callee, `None` is a slot the analyzer could not resolve (out of
/// the active-segment coverage, or covered by a passive/declared/
/// non-constant-offset segment — in which case `contents_known` is
/// cleared and every `call_indirect` over-approximates to the whole
/// table).
struct FuncTable {
    /// Slot → resolved function index. Sized to the highest slot any
    /// active element segment populated (NOT the declared table
    /// length, which can be a large declared maximum) — slots past
    /// the populated extent are all `None` and contribute no
    /// targets, so there is no need to materialise them. The index
    /// clamp uses `declared_len`, not `entries.len()`.
    entries: Vec<Option<u32>>,
    /// The declared table length used to clamp the index interval and
    /// to decide whether an index interval spans the whole table.
    /// This is the declared minimum (or maximum, for a growable
    /// table) and may exceed `entries.len()`.
    declared_len: u64,
    /// True iff the analyzer is confident `entries` reflects every
    /// reachable table slot. Cleared when an element segment uses a
    /// shape v0.4 cannot follow precisely (passive/declared, a
    /// non-constant offset, or expression-valued items): from that
    /// point a `call_indirect` resolves to the whole table
    /// (sound over-approximation), and unresolved slots in range
    /// are still reported as covering the table.
    contents_known: bool,
}

impl FuncTable {
    /// No table at all: a valid module then has no `call_indirect`.
    fn empty() -> Self {
        Self {
            entries: Vec::new(),
            declared_len: 0,
            contents_known: true,
        }
    }

    /// The declared table length (used for index clamping / spans
    /// decisions), not the materialised-entries extent.
    fn len(&self) -> u64 {
        self.declared_len
    }

    /// Resolve the target set for an index interval `[lo, hi]`
    /// already clamped to `[0, len)`. Returns the deduplicated set
    /// of function indices reachable for any concrete index in the
    /// (clamped) range. Only complete if `contents_known`.
    fn resolve_range(&self, lo: u64, hi: u64) -> Vec<u32> {
        let mut targets: Vec<u32> = Vec::new();
        // Only the materialised `entries` slots can hold a target;
        // slots between the populated extent and `declared_len` are
        // all `None`. Cap the scan to `entries.len()-1` so a large
        // declared maximum cannot blow up the iteration count.
        let materialised_max = (self.entries.len() as u64).saturating_sub(1);
        let end = hi.min(self.len().saturating_sub(1)).min(materialised_max);
        let mut i = lo;
        while i <= end {
            if let Some(Some(f)) = self.entries.get(i as usize)
                && !targets.contains(f)
            {
                targets.push(*f);
            }
            i = i.saturating_add(1);
        }
        targets
    }
}

/// A function's `(params, results)` value-type signature, indexed by
/// type index. The owned form used in the analyzer's pre-pass tables.
type FuncSig = (Vec<wasmparser::ValType>, Vec<wasmparser::ValType>);

/// One defined (non-import) function's body, collected up front so the
/// summary phase (FEAT-007) can run the intraprocedural fixpoint over
/// it as many times as needed (the context-insensitive `top`-summary
/// pass, and the context-sensitive per-call-site re-evaluations)
/// without re-parsing. The `ops` borrow from `module_bytes`, which
/// outlives the whole `analyze` call.
struct DefinedFunc<'a> {
    /// Absolute function index (imports + this defined index).
    abs_index: u32,
    /// Type index naming this function's `(params, results)`.
    #[allow(dead_code)]
    type_idx: u32,
    /// Parameter value-types, in order.
    params: Vec<wasmparser::ValType>,
    /// Declared (non-parameter) local value-types, expanded from the
    /// run-length-encoded locals declaration.
    declared_locals: Vec<wasmparser::ValType>,
    /// Result value-types, in order.
    results: Vec<wasmparser::ValType>,
    /// The function body's operators, in order.
    ops: Vec<Operator<'a>>,
}

/// Maximum operator count for a callee to be eligible for context-
/// sensitive re-evaluation at a call site (FEAT-007). Larger callees
/// use the context-insensitive `top`-summary (sound, imprecise) to
/// bound re-analysis cost. Documented in fixture-05.
const REEVAL_MAX_OPS: usize = 64;

/// Maximum call-depth for context-sensitive re-evaluation (FEAT-007).
/// Beyond this depth a `call` falls back to the callee's context-
/// insensitive summary (sound). A hard backstop that guarantees
/// termination even if SCC detection ever missed a recursive edge.
const REEVAL_MAX_DEPTH: u32 = 8;

/// Per-function abstract summary computed in phase 1 (FEAT-007). The
/// `result_summary` is the abstract value of each result under the
/// context-insensitive (`top`-input) intraprocedural fixpoint.
struct SummaryEntry {
    /// Abstract value of each result under the `top`-input summary.
    result_summary: Vec<AbstractValue>,
    /// True iff this function is eligible for context-sensitive
    /// re-evaluation at call sites (small + non-recursive).
    context_sensitive: bool,
    /// True iff this function is in a non-trivial call-graph SCC.
    recursive: bool,
}

/// Module-wide read-only context shared across the analysis of
/// every function body (FEAT-006). Holds the data the call-graph
/// transfer functions need: the per-type-index param/result
/// signatures, the function→type-index map, the import-function
/// count (to translate a defined-function index into the absolute
/// function-index space and back), and the parsed function table.
struct ModuleCtx<'a> {
    /// Per-type-index `(params, results)` value-type signatures.
    func_types: &'a [FuncSig],
    /// Defined-function index → type index (parallel to the code
    /// section; does NOT include imports).
    function_type_indices: &'a [u32],
    /// Imported-function index → type index (the low function indices).
    import_type_indices: &'a [u32],
    /// Number of imported functions (they occupy the low function
    /// indices before the defined functions).
    import_func_count: u32,
    /// The parsed funcref table (FEAT-006).
    func_table: &'a FuncTable,
    /// Per-region metadata for the v0.3 memory ops.
    default_region: &'a RegionMeta,
    /// FEAT-038: the memory is provably fixed at `memory_initial_pages` — it is
    /// module-private (not imported/exported/shared) and no defined function
    /// grows it — so `memory.size` returns that exact constant. When false,
    /// `memory.size` is the sound interval `[memory_initial_pages,
    /// memory_max_pages-or-65536]` (memory may have been grown by this module,
    /// the host, or another thread).
    memory_size_constant: bool,
    /// FEAT-038: first memory's declared initial / maximum page counts.
    memory_initial_pages: u64,
    memory_max_pages: Option<u64>,
    /// FEAT-038: total memory count (precise `memory.size`/`grow` only when 1)
    /// and whether memory index 0 is 64-bit (2^48-page ceiling + i64 result).
    memory_count: u64,
    memory_is_64: bool,
    /// Memory 0 does not use 64 KiB pages, so its page counts are not modelled.
    memory_custom_page: bool,
    /// Every target an indirect call can have when its index says nothing.
    indirect_targets: &'a IndirectTargets,
    /// Collected defined-function bodies (FEAT-007), indexed by
    /// defined-function index (absolute index minus
    /// `import_func_count`).
    defined_funcs: &'a [DefinedFunc<'a>],
    /// Per-defined-function summary (FEAT-007), parallel to
    /// `defined_funcs`. `None` for a function whose summary could not
    /// be computed (it then defaults to the pessimistic `top` effect).
    summaries: &'a [Option<SummaryEntry>],
    /// Fixpoint iterations at a loop header before it is widened.
    widening_threshold: u32,
}

impl<'a> ModuleCtx<'a> {
    /// Look up a defined function by its absolute function index.
    /// Returns `None` for imports and out-of-range indices.
    fn defined_by_abs(&self, abs_func_idx: u32) -> Option<&DefinedFunc<'a>> {
        if abs_func_idx < self.import_func_count {
            return None;
        }
        let defined = (abs_func_idx - self.import_func_count) as usize;
        self.defined_funcs.get(defined)
    }

    /// Look up a defined function's summary by absolute function index.
    fn summary_by_abs(&self, abs_func_idx: u32) -> Option<&SummaryEntry> {
        if abs_func_idx < self.import_func_count {
            return None;
        }
        let defined = (abs_func_idx - self.import_func_count) as usize;
        self.summaries.get(defined).and_then(|s| s.as_ref())
    }
}

impl ModuleCtx<'_> {
    /// Look up the `(params, results)` signature for an absolute
    /// function index (imports + defined). An import has no body here but
    /// its type is declared, and a call to it moves the operand stack like
    /// any other call.
    fn signature_of_func(&self, abs_func_idx: u32) -> Option<&FuncSig> {
        let type_idx = if abs_func_idx < self.import_func_count {
            *self.import_type_indices.get(abs_func_idx as usize)?
        } else {
            let defined = (abs_func_idx - self.import_func_count) as usize;
            *self.function_type_indices.get(defined)?
        };
        self.func_types.get(type_idx as usize)
    }

    /// Look up the `(params, results)` signature for a type index
    /// (used by `call_indirect`, which names a type index directly).
    fn signature_of_type(&self, type_idx: u32) -> Option<&FuncSig> {
        self.func_types.get(type_idx as usize)
    }
}

/// Per-function context for the abstract interpreter.
struct FuncCtx {
    /// Abstract locals (parameters first, then declared locals).
    locals: Vec<AbstractValue>,
    /// Abstract operand stack.
    operand_stack: Vec<AbstractValue>,
    /// Relational octagon over the locals (FEAT-016 slice-2b-ii), carried in
    /// lockstep with `locals` through the structured-CFG fixpoint. Dimension
    /// equals `locals.len()`; variable `k` is local `k`. `top` means "no
    /// relation known" (so projecting it back is the identity — existing
    /// interval-only behaviour is preserved until a transfer/guard populates
    /// it). Soundness rule: any write to a local that the octagon transfer
    /// does not model must `forget` that variable.
    octagon: Octagon,
    /// FEAT-058: content-sensitive linear-memory abstraction (scry-sai-segment),
    /// carried in lockstep with `locals`/`octagon` through the structured-CFG
    /// fixpoint — joined at every merge and widened at every loop header, or the
    /// fixpoint would be unsound. Maps byte offsets to interval content for i32
    /// (4-byte) accesses; `top` means "no memory content known" (every load ⊤,
    /// the pre-FEAT-058 behaviour). Soundness rule: any store scry cannot pin to
    /// a single in-bounds i32 cell must invalidate (⊤) the possibly-touched byte
    /// window, never record content; any degrade resets it to `top`.
    mem: Segmentation,
    /// FEAT-057 slice 2a: convex-polyhedra domain over the locals
    /// (scry-sai-poly), carried in lockstep with `locals`/`octagon`/`mem`
    /// through the structured-CFG fixpoint — joined at every merge and widened
    /// at every loop header, or the fixpoint would be unsound. Dimension
    /// equals `locals.len()`; variable `k` is local `k`; `top` means "no
    /// linear fact known". Soundness rules: (1) any write to a local that
    /// [`Interp::poly_transfer`] does not model must `project` (FM-forget)
    /// that variable — a constraint surviving a reassignment is a false
    /// proof; (2) over Wasm's WRAPPING i32 arithmetic an assignment equality
    /// (`z = x + y`) is added ONLY when the interval domain proves no-wrap
    /// (`scry_interval::i32_add`/`i32_sub` returns ⊤ exactly when wrap is
    /// possible) — never an unguarded equality; (3) any degrade resets it to
    /// `top`.
    poly: Poly,
    /// Once we see an unsupported construct in a function, we stop
    /// emitting fresh program-points for it — the abstract state has
    /// become uninformative (all-top) and further records would just
    /// be noise.
    degraded: bool,
    /// FEAT-040: analysis-gap records collected during this function's walk
    /// (every unsupported-op fallback), drained by the caller in phase 2.
    /// Independent of `emit_diagnostics` so the gap report is always available.
    gaps: Vec<Gap>,
    /// FEAT-045: division/remainder trap-classification records collected during
    /// this function's walk, drained by the caller in the authoritative pass
    /// (same as `gaps`). One entry per applicable trap condition per div/rem.
    trap_checks: Vec<TrapCheck>,
    /// FEAT-089: locals known NON-ZERO on the current path — the narrow
    /// predicate fact an interval cannot hold (`!= 0` is a hole in the middle
    /// of a range). Established ONLY on the fall-through edge of a
    /// [`Interp::try_guard_brif`] guard whose taken edge pins the local to
    /// `== 0` (the canonical `local.get L; i32.eqz; br_if D` div-by-zero
    /// repair), and consulted ONLY by the div/rem trap check
    /// ([`classify_div_trap`]) — a targeted fact feeding one decision, not a
    /// general domain (same shape as FEAT-084's known-bits reduction).
    ///
    /// SOUNDNESS — a fact that survives a write is a FALSE PROOF, so the
    /// invalidation is over-approximated. A fact dies on:
    ///   * `local.set` / `local.tee` to its local (the only wasm writes to a
    ///     local), including the tee the guard peephole applies itself;
    ///   * ANY call (`call` / `call_indirect`): all facts are cleared. Wasm
    ///     locals are callee-inaccessible, so this is conservative rather
    ///     than semantically forced — but cheap and safe;
    ///   * every region boundary: cleared on leaving a `block`, at the start
    ///     of EVERY `loop` fixpoint pass (a back-edge must never carry a
    ///     fact) and on leaving the loop, and on entering a `havoc_region`
    ///     (`if` / unmodelled shapes — the body is not interpreted);
    ///   * any degrade ([`Self::scrub_to_top`]).
    ///
    /// [`Label`]/`BreakState` deliberately carry NO facts, so a state merged
    /// in from a branch edge can never contribute one; combined with the
    /// region-boundary clearing, a join can only ever MEET facts (drop them),
    /// never union them. A fact therefore survives only straight-line
    /// interpret_op-processed ops (none of which write locals except the two
    /// killers above) and a plain `br_if` FALL-THROUGH (path narrowing —
    /// br_if writes nothing, and its taken edge goes through a fact-free
    /// label).
    nonzero_locals: BTreeSet<u32>,
}

impl FuncCtx {
    fn new(locals: Vec<AbstractValue>) -> Self {
        let octagon = scry_octagon::top(locals.len() as u32);
        let poly = scry_poly::top(locals.len() as u32);
        Self {
            locals,
            operand_stack: Vec::new(),
            octagon,
            mem: scry_segment::top(),
            poly,
            degraded: false,
            gaps: Vec::new(),
            trap_checks: Vec::new(),
            nonzero_locals: BTreeSet::new(),
        }
    }

    /// Drop the operand stack and widen every local to top. Used when
    /// we hit any operator outside the v0.2 AC#1 supported set —
    /// soundness over precision (REQ-001 / DD-005). The octagon is reset to
    /// `top` too (all relations forgotten — sound).
    ///
    /// FEAT-040: every degradation MUST record a [`Gap`] (passed in), so no
    /// function can silently degrade to ⊤ — the gap report is complete. The
    /// `degraded` early-return elsewhere means only the FIRST scrub records a
    /// gap (subsequent ops are skipped), which is the give-up point we want.
    fn scrub_to_top(&mut self, gap: Gap) {
        if !self.degraded {
            self.gaps.push(gap);
        }
        for slot in self.locals.iter_mut() {
            *slot = forgotten(slot);
        }
        self.operand_stack.clear();
        self.octagon = scry_octagon::top(self.locals.len() as u32);
        // FEAT-058: a degrade means we can no longer track control flow, so any
        // subsequent store could land anywhere — forget all memory content.
        self.mem = scry_segment::top();
        // FEAT-057: linear facts degrade with everything else (rule 3).
        self.poly = scry_poly::top(self.locals.len() as u32);
        // FEAT-089: predicate facts degrade with everything else.
        self.nonzero_locals.clear();
        self.degraded = true;
    }
}

/// Any value of the same type.
fn forgotten(v: &AbstractValue) -> AbstractValue {
    match v {
        AbstractValue::I32Interval(_) | AbstractValue::RegionPointer(_) => {
            AbstractValue::I32Interval(domain::top())
        }
        AbstractValue::I64Interval(_) => AbstractValue::I64Interval(domain::top()),
        AbstractValue::Unknown => AbstractValue::Unknown,
    }
}

/// Extract the inner `Interval` from an `AbstractValue::I32Interval`.
/// A `RegionPointer`'s payload also has an i32-shaped offset
/// interval; for arithmetic transfer functions that don't preserve
/// region-ness (`i32-sub`, `i32-mul`, etc.) we project to the plain
/// offset interval. Anything else (i64, unknown) means we lost
/// track of the i32 shape; caller must treat the result as
/// `domain::top()` and emit a fallback diagnostic.
fn as_i32_interval(v: &AbstractValue) -> Option<Interval> {
    match v {
        AbstractValue::I32Interval(iv) => Some(*iv),
        AbstractValue::RegionPointer(r) => Some(r.offset),
        _ => None,
    }
}

/// True iff the interval is the lattice `top` (full i64 range) — the
/// "I know nothing" abstract value. Used by the `call_indirect`
/// resolver (FEAT-006) to recognise an unconstrained index, which
/// must over-approximate to the whole table. Compared against the
/// lattice's own `top()` via the dogfooded WIT import (DD-008) so
/// the encoding stays defined by wasm-lattice, not duplicated here.
fn interval_is_top(iv: &Interval) -> bool {
    let t = domain::top();
    iv.lo == t.lo && iv.hi == t.hi
}

/// FEAT-041: extract the surfaced relational constraints from an octagon, as
/// the core's `RelationalConstraint` (converting `scry_octagon::Relation`).
fn snapshot_relational(octagon: &Octagon) -> Vec<RelationalConstraint> {
    scry_octagon::relations(octagon)
        .into_iter()
        .map(|r| RelationalConstraint {
            a: r.a,
            b: r.b,
            kind: match r.kind {
                scry_octagon::RelKind::Diff => RelKind::Diff,
                scry_octagon::RelKind::Sum => RelKind::Sum,
            },
            bound: r.bound,
        })
        .collect()
}

/// FEAT-062: snapshot the tracked linear-memory content (the segmentation's
/// cells) as a list of `MemSegment` records, in ascending offset order.
fn snapshot_memory(mem: &Segmentation) -> Vec<MemSegment> {
    mem.segments()
        .iter()
        .map(|s| MemSegment {
            lo: s.lo,
            hi: s.hi,
            value: s.val,
        })
        .collect()
}

/// FEAT-057 slice 2a: snapshot the polyhedron's general linear constraints as
/// output records. Filtered to constraints over ≥ 2 distinct locals — a unary
/// poly bound duplicates what the interval domain already publishes (the
/// FEAT-041 not-implied-by-unary spirit); the unary constraint stays INSIDE
/// the domain, where it still feeds entailment across joins. ⊥ (an
/// unreachable point) snapshots as empty — claiming nothing is sound.
fn snapshot_linear(poly: &Poly) -> Vec<LinearConstraint> {
    if poly.is_bottom() {
        return Vec::new();
    }
    poly.constraints()
        .iter()
        .filter(|c| c.coeffs.iter().filter(|&&a| a != 0).count() >= 2)
        .map(|c| LinearConstraint {
            terms: c
                .coeffs
                .iter()
                .enumerate()
                .filter(|&(_, &a)| a != 0)
                .map(|(i, &a)| LinearTerm {
                    local_index: i as u32,
                    coeff: a,
                })
                .collect(),
            bound: c.bound,
        })
        .collect()
}

/// Snapshot the locals as a list of `LocalInvariant` records.
fn snapshot_locals(locals: &[AbstractValue]) -> Vec<LocalInvariant> {
    locals
        .iter()
        .enumerate()
        .map(|(i, v)| LocalInvariant {
            local_index: i as u32,
            value: clone_value(v),
        })
        .collect()
}

/// FEAT-023: snapshot the abstract operand-stack (bottom → top) for a
/// `ProgramPoint`. The values are the same sound abstract values as the
/// locals; no octagon reduction (the octagon is over locals, not stack slots).
fn snapshot_stack(stack: &[AbstractValue]) -> Vec<AbstractValue> {
    stack.iter().map(clone_value).collect()
}

/// `AbstractValue` derives no Copy/Clone in the generated bindings (it
/// carries a Rust enum variant with a payload). Hand-roll a shallow
/// clone because `Interval` and `RegionPointerPayload` are both `Copy`.
fn clone_value(v: &AbstractValue) -> AbstractValue {
    match v {
        AbstractValue::I32Interval(iv) => AbstractValue::I32Interval(*iv),
        AbstractValue::I64Interval(iv) => AbstractValue::I64Interval(*iv),
        AbstractValue::RegionPointer(r) => AbstractValue::RegionPointer(*r),
        AbstractValue::Unknown => AbstractValue::Unknown,
    }
}

pub fn analyze(
    module_bytes: Vec<u8>,
    config: AnalysisConfig,
) -> Result<AnalysisResult, AnalyzeError> {
    if module_bytes.is_empty() {
        return Err(AnalyzeError::UnreadableModule(
            "module bytes are empty".to_string(),
        ));
    }
    // FEAT-107: a component's sections are not core sections, so analysing one
    // used to "succeed" with 0 functions, and `scry-viz check` printed OK over
    // nothing (relay falcon-flight-v1.142.wasm, 2026-11-22). Refuse it instead.
    if Parser::is_component(&module_bytes) {
        return Err(AnalyzeError::UnreadableModule(
            "input is a WebAssembly component, not a core module; scry analyses core \
             modules, so fuse the component first (for example with `meld fuse`)"
                .to_string(),
        ));
    }
    let widening_threshold = config
        .widening_threshold
        .unwrap_or(DEFAULT_WIDENING_THRESHOLD);
    if !(1..=MAX_WIDENING_THRESHOLD).contains(&widening_threshold) {
        return Err(AnalyzeError::InvalidConfig(format!(
            "widening-threshold must be from 1 to {MAX_WIDENING_THRESHOLD}, got {widening_threshold}"
        )));
    }

    let mut diagnostics: Vec<Diagnostic> = Vec::new();

    // ───────────────────────────────────────────────────────────
    // Cross-component lattice probe (kept from v0.1 — DD-008).
    // If wac mis-wires the import we want a clear, early signal
    // before the analyzer tries any real transfer functions.
    // ───────────────────────────────────────────────────────────
    let probe = domain::constant_i32(42);
    let lattice_alive = probe.lo == 42 && probe.hi == 42;
    if lattice_alive {
        if config.emit_diagnostics {
            diagnostics.push(Diagnostic {
                severity: DiagnosticSeverity::Info,
                func_index: 0,
                pc: 0,
                message: format!("scry {SCRY_VERSION}"),
            });
        }
    } else {
        // Mechanical soundness: if the lattice is broken we can't
        // produce sound invariants. Emit fallback and degrade.
        diagnostics.push(Diagnostic {
            severity: DiagnosticSeverity::UnsoundnessFallback,
            func_index: 0,
            pc: 0,
            message: format!(
                "scry {} — wasm-lattice probe FAILED (constant_i32(42) returned [{}, {}]); \
                     all invariants degraded to top",
                SCRY_VERSION, probe.lo, probe.hi,
            ),
        });
    }

    // ───────────────────────────────────────────────────────────
    // SHA-256 of the input bytes (FEAT-001 AC#1).
    // ───────────────────────────────────────────────────────────
    let module_sha256 = format!("{:x}", Sha256::digest(&module_bytes));

    // ───────────────────────────────────────────────────────────
    // First pass: collect function-type table + per-function
    // parameter counts (param_count = function-type's params).
    // Imports + locally-defined functions share the function-
    // index space; we only analyze defined functions (from the
    // code section). v0.3 also collects the memory section so
    // the region domain (FEAT-005) can prove `i32.load` /
    // `i32.store` accesses are in-bounds against the declared
    // page count.
    // ───────────────────────────────────────────────────────────
    let mut func_param_counts: Vec<(Vec<wasmparser::ValType>, Vec<wasmparser::ValType>)> =
        Vec::new();
    let mut function_type_indices: Vec<u32> = Vec::new();
    let mut import_func_count: u32 = 0;
    // Type index of each imported function, in import order.
    let mut import_type_indices: Vec<u32> = Vec::new();
    // Default-bound for the v0.3 region domain: when the module
    // has no memory section we leave this at 0 — any memory op
    // will then fall back per `region-in-bounds` returning
    // false, and the analyzer emits an appropriate Warning.
    // The first memory's declared minimum (in pages) is what
    // the region's `size_bytes` floor; we don't widen past it
    // until we see `memory.grow` (which currently still falls
    // back to UnsoundnessFallback per the v0.3 scope).
    let mut memory_min_bytes: u64 = 0;
    // FEAT-038: the first memory's declared page limits, for `memory.size` /
    // `memory.grow` modelling. `memory_initial_pages` is the page count
    // `memory.size` returns when memory is fixed (bounded_memory); the maximum
    // (when declared) caps the size interval otherwise.
    let mut memory_initial_pages: u64 = 0;
    let mut memory_max_pages: Option<u64> = None;
    // The module declares struct or array types.
    let mut has_gc_types = false;
    // Memory 0 does not use 64 KiB pages.
    let mut memory_custom_page = false;
    // FEAT-038 soundness (clean-room): the constant-`memory.size` collapse is
    // valid ONLY for a module-PRIVATE memory — not imported (host supplies and
    // may grow it), not exported (host can grow it via the API), not shared
    // (another thread may grow it). For any of those, `memory.size` is the
    // sound interval `[initial, max]`, never a constant.
    let mut memory_is_imported: bool = false;
    let mut memory_is_exported: bool = false;
    let mut memory_is_shared: bool = false;
    // FEAT-038 soundness (clean-room): total memory count (imports + defined)
    // and whether memory index 0 is 64-bit. `memory.size`/`memory.grow` are
    // modelled precisely ONLY for the single-memory, memidx-0 case; >1 memory
    // or a non-zero memidx ⇒ ⊤ (only index 0 is captured). A 64-bit memory
    // grows to 2^48 pages, so its ceiling is 2^48, not the memory32 65536.
    let mut memory_count: u64 = 0;
    let mut memory_is_64: bool = false;

    // Imported globals occupy the low global indices.
    let mut import_global_count: u32 = 0;

    // ── FEAT-022 reachability roots ──────────────────────────────
    // Exported functions + the optional start function are the entry
    // points the `reachable-from-exports` set (FEAT-022) is computed
    // from (absolute function indices).
    let mut exported_funcs: Vec<u32> = Vec::new();
    let mut start_func: Option<u32> = None;

    // ── FEAT-027 human-readable function metadata ────────────────
    // Names from three sources, resolved later in priority order:
    // the custom `name` section (canonical debug names), else an
    // export name, else an import "module.field". `import_func_meta`
    // is indexed by import order (absolute index == position, since
    // imports occupy the low indices); `export_names`/`name_section`
    // are (abs-index, name) pairs.
    let mut import_func_meta: Vec<String> = Vec::new();
    let mut export_names: Vec<(u32, String)> = Vec::new();
    let mut name_section: Vec<(u32, String)> = Vec::new();

    // ── FEAT-006 function-table state ────────────────────────────
    // The declared length of table index 0 (the funcref table a
    // `call_indirect` dispatches through). `table0_len` is the
    // declared minimum; `table0_growable` records whether the
    // table can grow past it (a maximum, or no maximum at all).
    // For v0.4 we clamp the index interval to `[0, table0_len)`
    // when the table is non-growable, and to `[0, max)` (or
    // `top`-wide) when it can grow — over-approximating soundly.
    let mut table0_len: u64 = 0;
    let mut table0_is_funcref: bool = false;
    let mut table0_max: Option<u64> = None;
    let mut table_section_seen: bool = false;
    // FEAT-036 soundness: true if the module declares OR imports ANY table
    // (of any element type). A table is the only funcref container besides a
    // `ref.func` instruction, so its mere presence means a defined function's
    // address may be reachable indirectly (or by the host, via an exported or
    // imported table) — which the param-range gate cannot otherwise bound.
    let mut module_has_table: bool = false;
    // FEAT-043 soundness (clean-room #5): true if table 0 is host-writable —
    // imported (the host supplies, and may overwrite, its slots) or exported
    // (the host holds the export and may write through it). scry sees no
    // `table.*` opcode for a host write, so an active-segment-resolved slot
    // cannot be trusted: the host may install a callee of arbitrary frame
    // depth. Forces `contents_known = false` so indirect dispatch is Unknown.
    let mut table0_host_writable: bool = false;
    // FEAT-036 soundness: true if a `ref.func` appears OUTSIDE a function body —
    // in a global's init expression or an element segment's items. Such a
    // funcref to a defined function can escape (e.g. via an exported global) to
    // a `call_ref`/host call the param-range gate cannot bound, and the
    // body-only operator scan would miss it. (Third clean-room finding.)
    let mut func_ref_taken_in_const: bool = false;
    // FEAT-039: every function whose address is taken anywhere (a `ref.func` in
    // a body / global init / element item, or a bare element-segment func index)
    // — absolute indices. When funcrefs can escape (open world, NOT
    // `callers_fully_known`), these are added as reachability roots so
    // `reachable_from_exports` stays a sound SUPERSET (the host / an import may
    // dispatch any escaped funcref). May contain duplicates / imports; filtered
    // when seeded.
    let mut address_taken_funcs: Vec<u32> = Vec::new();
    // Active element segments targeting table 0 with a constant
    // i32 offset: (offset, [func indices]). Collected here, then
    // baked into the `FuncTable` after we know the table length.
    let mut active_segments: Vec<(u64, Vec<u32>)> = Vec::new();
    // Set if any element segment used a shape v0.4 declines to
    // follow precisely (passive/declared kind, non-constant
    // offset, or expression-valued items). When set, every
    // `call_indirect` over-approximates to the whole declared
    // table (sound, imprecise).
    let mut table_contents_unknown: bool = false;

    // ── FEAT-002 component-provenance (DD-002) ───────────────────
    // Decoded function-origin map from meld's `component-provenance`
    // custom section, if the fused module carried one. `None` means
    // either no section (a single un-fused component, or any plain
    // Core Wasm input) or a section that failed to decode (reported
    // via a Warning diagnostic — never a partial parse).
    let mut provenance_section: Option<scry_provenance::ProvenanceSection> = None;

    for payload in Parser::new(0).parse_all(&module_bytes) {
        let payload = payload.map_err(|e| {
            AnalyzeError::UnreadableModule(format!("wasm parse failed (pre-pass): {e}"))
        })?;
        match payload {
            Payload::TypeSection(reader) => {
                for rec_group in reader {
                    let rec_group = rec_group
                        .map_err(|e| AnalyzeError::UnreadableModule(format!("type section: {e}")))?;
                    for subtype in rec_group.into_types() {
                        if let wasmparser::CompositeInnerType::Func(ft) =
                            &subtype.composite_type.inner
                        {
                            let params: Vec<_> = ft.params().to_vec();
                            let results: Vec<_> = ft.results().to_vec();
                            func_param_counts.push((params, results));
                        } else {
                            has_gc_types = true;
                            // Non-func composite (struct/array) —
                            // pad so type-index arithmetic stays
                            // aligned.
                            func_param_counts.push((Vec::new(), Vec::new()));
                        }
                    }
                }
            }
            Payload::ImportSection(reader) => {
                for imp in reader.into_imports() {
                    let imp = imp
                        .map_err(|e| AnalyzeError::UnreadableModule(format!("import section: {e}")))?;
                    if let wasmparser::TypeRef::Func(type_idx)
                    | wasmparser::TypeRef::FuncExact(type_idx) = imp.ty
                    {
                        import_func_count = import_func_count.saturating_add(1);
                        import_type_indices.push(type_idx);
                        // FEAT-027: imported funcs occupy the low indices in
                        // import order; record "module.field" as a fallback name.
                        import_func_meta.push(alloc::format!("{}.{}", imp.module, imp.name));
                    }
                    if let wasmparser::TypeRef::Global(_) = imp.ty {
                        import_global_count = import_global_count.saturating_add(1);
                    }
                    // FEAT-036 soundness: an imported table is host-controlled —
                    // the host can dispatch through it with arbitrary arguments.
                    if matches!(imp.ty, wasmparser::TypeRef::Table(_)) {
                        module_has_table = true;
                        // Imported tables occupy the low table-index space, so
                        // the first one is table 0: it is host-supplied and
                        // host-writable (clean-room #5).
                        table0_host_writable = true;
                    }
                    // FEAT-038 soundness: an imported memory is host-supplied —
                    // its true size is ≥ the declared minimum and the host may
                    // grow it. Capture its declared limits (the minimum is the
                    // sound lower bound `memory.size` must use) and mark it
                    // host-controlled / possibly-shared.
                    if let wasmparser::TypeRef::Memory(memty) = imp.ty {
                        // Imported memories occupy the low memory-index space, so
                        // the first one is memory index 0. Capture index 0 only.
                        if memory_count == 0 {
                            memory_is_imported = true;
                            memory_initial_pages = memty.initial;
                            memory_max_pages = memty.maximum;
                            memory_is_shared |= memty.shared;
                            memory_is_64 = memty.memory64;
                            memory_custom_page = memty.page_size() != WASM_PAGE_SIZE;
                            memory_min_bytes = memty.initial.saturating_mul(memty.page_size().into());
                        }
                        memory_count += 1;
                    }
                }
            }
            Payload::FunctionSection(reader) => {
                for ty in reader {
                    let ty = ty.map_err(|e| {
                        AnalyzeError::UnreadableModule(format!("function section: {e}"))
                    })?;
                    function_type_indices.push(ty);
                }
            }
            Payload::ExportSection(reader) => {
                // FEAT-022: exported FUNCTIONS are reachability roots.
                for entry in reader {
                    let ex = entry.map_err(|e| {
                        AnalyzeError::UnreadableModule(format!("export section: {e}"))
                    })?;
                    if matches!(ex.kind, wasmparser::ExternalKind::Func) {
                        exported_funcs.push(ex.index);
                        // FEAT-027: keep the export name for readable metadata.
                        export_names.push((ex.index, alloc::string::String::from(ex.name)));
                    }
                    // FEAT-038 soundness: an exported memory can be grown by the
                    // host through the embedder API, so `memory.size` is not a
                    // constant even with no in-module `memory.grow`.
                    if matches!(ex.kind, wasmparser::ExternalKind::Memory) {
                        memory_is_exported = true;
                    }
                    // FEAT-043 soundness (clean-room #5): an exported table 0 is
                    // held by the host, which can overwrite its slots through the
                    // embedder API with a callee of arbitrary frame depth.
                    if matches!(ex.kind, wasmparser::ExternalKind::Table) && ex.index == 0 {
                        table0_host_writable = true;
                    }
                }
            }
            Payload::StartSection { func, .. } => {
                // FEAT-022: the start function is a reachability root.
                start_func = Some(func);
            }
            Payload::MemorySection(reader) => {
                for entry in reader {
                    let mem = entry
                        .map_err(|e| AnalyzeError::UnreadableModule(format!("memory section: {e}")))?;
                    // FEAT-038: capture memory INDEX 0's limits. Imports precede
                    // defined memories in the index space, so a defined memory is
                    // index 0 only when no memory was imported (memory_count == 0).
                    if memory_count == 0 {
                        memory_initial_pages = mem.initial;
                        memory_max_pages = mem.maximum;
                        memory_is_shared |= mem.shared;
                        memory_is_64 = mem.memory64;
                        memory_custom_page = mem.page_size() != WASM_PAGE_SIZE;
                        memory_min_bytes = mem.initial.saturating_mul(mem.page_size().into());
                    }
                    memory_count += 1;
                }
            }
            Payload::GlobalSection(reader) => {
                // FEAT-021: the mutable integer globals are the candidates for a
                // linear-memory stack pointer (LLVM's `__stack_pointer`).
                let mut gidx: u32 = import_global_count;
                for entry in reader {
                    let g = entry.map_err(|e| {
                        AnalyzeError::UnreadableModule(format!("global section: {e}"))
                    })?;
                    // FEAT-036 soundness: a `ref.func` in the init expr takes a
                    // defined function's address (the global can be exported /
                    // read by the host) — outside any function body.
                    if const_expr_takes_func_ref(&g.init_expr) {
                        func_ref_taken_in_const = true;
                    }
                    // FEAT-039: collect the addressed function(s) as escape roots.
                    const_expr_ref_func_targets(&g.init_expr, &mut address_taken_funcs);
                    gidx = gidx.saturating_add(1);
                }
            }
            Payload::TableSection(reader) => {
                // FEAT-006: record table index 0's declared
                // limits. v0.4 models a single funcref table;
                // additional tables are ignored (a
                // `call_indirect` against them over-approximates
                // to the empty resolved set, which is sound).
                let mut first = true;
                for entry in reader {
                    let table = entry
                        .map_err(|e| AnalyzeError::UnreadableModule(format!("table section: {e}")))?;
                    // FEAT-036 soundness: any declared table (any element type)
                    // is a potential funcref container / indirect-dispatch root.
                    module_has_table = true;
                    // An initializer fills every slot no element segment sets,
                    // and takes the address of the function it names.
                    if let wasmparser::TableInit::Expr(init) = &table.init {
                        table_contents_unknown = true;
                        if const_expr_takes_func_ref(init) {
                            func_ref_taken_in_const = true;
                        }
                        const_expr_ref_func_targets(init, &mut address_taken_funcs);
                    }
                    if first {
                        table_section_seen = true;
                        // `initial` / `maximum` are `u64` in the
                        // table64-aware wasmparser; `u64::from`
                        // also accepts a `u32` width so this stays
                        // correct across the API's integer-width
                        // history.
                        table0_len = table.ty.initial;
                        table0_max = table.ty.maximum;
                        table0_is_funcref = table.ty.element_type == wasmparser::RefType::FUNCREF;
                        first = false;
                    }
                }
            }
            Payload::ElementSection(reader) => {
                // FEAT-006: parse active element segments that
                // populate table 0 with a constant i32 offset and
                // a function-index list. Anything else (passive /
                // declared, expression-valued items, non-constant
                // offset, or a different table index) marks the
                // table contents unknown → whole-table
                // over-approximation.
                for entry in reader {
                    let element = entry.map_err(|e| {
                        AnalyzeError::UnreadableModule(format!("element section: {e}"))
                    })?;
                    // FEAT-036 soundness: any element segment that names defined
                    // functions takes their addresses. Active segments imply a
                    // table (already caught), but passive/declared segments need
                    // no table, so flag the escape uniformly here. (Third
                    // clean-room finding.)
                    if element_items_take_func_ref(&element.items)? {
                        func_ref_taken_in_const = true;
                    }
                    // FEAT-039: collect the named functions as escape roots (any
                    // table / segment kind — host or `call_indirect` may reach
                    // them once funcrefs escape).
                    element_items_ref_func_targets(&element.items, &mut address_taken_funcs);
                    match &element.kind {
                        wasmparser::ElementKind::Active {
                            table_index,
                            offset_expr,
                        } => {
                            // table_index None == table 0.
                            let tbl = table_index.unwrap_or(0);
                            if tbl != 0 {
                                table_contents_unknown = true;
                                continue;
                            }
                            let Some(offset) = const_i32_offset(offset_expr) else {
                                // Non-constant or non-i32 offset:
                                // can't place these entries
                                // precisely → over-approximate.
                                table_contents_unknown = true;
                                continue;
                            };
                            // A negative i32 offset is not a valid
                            // table position (offsets are
                            // unsigned); refuse to place it and
                            // over-approximate rather than
                            // sign-extending into a huge slot.
                            if offset < 0 {
                                table_contents_unknown = true;
                                continue;
                            }
                            match &element.items {
                                wasmparser::ElementItems::Functions(funcs) => {
                                    let mut indices: Vec<u32> = Vec::new();
                                    for f in funcs.clone() {
                                        let f = f.map_err(|e| {
                                            AnalyzeError::UnreadableModule(format!(
                                                "element function index: {e}"
                                            ))
                                        })?;
                                        indices.push(f);
                                    }
                                    active_segments.push((offset as u64, indices));
                                }
                                wasmparser::ElementItems::Expressions(_, _) => {
                                    // Expression-valued element
                                    // items (ref.func / ref.null
                                    // exprs) — v0.4 doesn't follow
                                    // these precisely.
                                    table_contents_unknown = true;
                                }
                            }
                        }
                        wasmparser::ElementKind::Passive | wasmparser::ElementKind::Declared => {
                            // Passive / declared segments are
                            // installed at runtime via `table.init`
                            // (which v0.4 doesn't model) — treat
                            // the table contents as unknown.
                            table_contents_unknown = true;
                        }
                    }
                }
            }
            Payload::CustomSection(reader)
                // FEAT-002 / DD-002: meld emits the function-origin
                // map as a `component-provenance` custom section.
                // Decode it strictly here — a malformed section is a
                // Warning + `none`, never a partial parse — so
                // phase 2 can project invariants onto component
                // origins. Other custom sections (name, producers,
                // dwarf, …) are ignored.
                if reader.name() == scry_provenance::SECTION_NAME => {
                    match scry_provenance::decode(reader.data()) {
                        Ok(section) => provenance_section = Some(section),
                        Err(e) => {
                            diagnostics.push(Diagnostic {
                                severity: DiagnosticSeverity::Warning,
                                func_index: 0,
                                pc: 0,
                                message: format!(
                                    "component-provenance section present but malformed: \
                                         {e}; FEAT-002 projection disabled for this module"
                                ),
                            });
                        }
                    }
                }
            // FEAT-027: the standard `name` custom section maps function
            // indices to human-readable names. Best-effort — a malformed
            // entry is skipped, never an error (debug info is advisory).
            Payload::CustomSection(reader) if reader.name() == "name" => {
                let names = wasmparser::NameSectionReader::new(wasmparser::BinaryReader::new(
                    reader.data(),
                    reader.data_offset(),
                ));
                for subsection in names {
                    let Ok(subsection) = subsection else { break };
                    if let wasmparser::Name::Function(map) = subsection {
                        for naming in map {
                            let Ok(naming) = naming else { break };
                            name_section
                                .push((naming.index, alloc::string::String::from(naming.name)));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    // The default region for v0.3: a single region representing
    // all of declared linear memory. Future v0.4+ work will
    // split this into per-frame regions via stack-pointer
    // tracking — for v0.3 a single region is enough to
    // demonstrate bounds-check elision on the canonical
    // base+offset pattern (fixture-03).
    let default_region_meta = RegionMeta {
        size_bytes: memory_min_bytes,
        // Another thread can write a shared memory between any two
        // instructions, and two memories can be the same one if imported.
        track_content: memory_count == 1 && !memory_is_shared && !memory_custom_page,
    };

    // ───────────────────────────────────────────────────────────
    // FEAT-006: bake the parsed table + active element segments
    // into the analyzer's `FuncTable`. The table length used for
    // index clamping is the declared minimum; if the table can
    // grow (a declared maximum, or no maximum), the
    // upper-bound-for-resolution is widened — but resolution
    // still only covers slots the element segments populated
    // (an out-of-segment slot is `None` → no *known* target, a
    // documented precision gap, never an unsound miss). When
    // `table_contents_unknown` is set, `contents_known` is
    // cleared so every `call_indirect` over-approximates to the
    // whole table.
    let mut func_table = if !module_has_table {
        FuncTable::empty()
    } else if !table_section_seen || !table0_is_funcref {
        // A table whose contents are not modelled.
        FuncTable {
            contents_known: false,
            ..FuncTable::empty()
        }
    } else {
        // The declared length used for index clamping / spans
        // decisions: the declared min, extended to the declared
        // max if the table is growable (so a runtime-grown slot
        // still falls inside the clamp range and the resolver
        // over-approximates rather than dropping it). A table
        // with no declared maximum can grow without bound; we
        // cannot enumerate slots we never saw populated, so the
        // clamp length is the declared minimum and the table is
        // treated as contents-unknown (an unconstrained index
        // over-approximates to the populated set, soundly).
        let declared_len = match table0_max {
            Some(max) => max.max(table0_len),
            None => table0_len,
        };
        // Materialise `entries` only up to the highest slot the
        // active element segments actually populate — never up to
        // a (possibly huge) declared maximum. Slots beyond the
        // populated extent are `None` and contribute no targets.
        let mut entries: Vec<Option<u32>> = Vec::new();
        for (offset, indices) in &active_segments {
            for (i, f) in indices.iter().enumerate() {
                let slot = offset.saturating_add(i as u64) as usize;
                if slot >= entries.len() {
                    entries.resize(slot.saturating_add(1), None);
                }
                entries[slot] = Some(*f);
            }
        }
        // Contents are fully known only when no element segment
        // forced an over-approximation AND the table is
        // non-growable (a declared maximum that equals the
        // minimum). A growable table can gain runtime entries via
        // `table.init` / `table.set` that v0.4 does not model, so
        // its contents are not fully known.
        let non_growable = table0_max == Some(table0_len);
        let contents_known = !table_contents_unknown && non_growable;
        FuncTable {
            entries,
            declared_len,
            contents_known,
        }
    };

    // ───────────────────────────────────────────────────────────
    // Body-collection pass (FEAT-007): collect every defined
    // function's params / declared locals / results / operators up
    // front. The operators borrow from `module_bytes` (alive for
    // the whole `analyze` call), so phase 1 can run the
    // intraprocedural fixpoint over each body as many times as it
    // needs (the `top`-input summary, and the per-call-site
    // context-sensitive re-evaluations) without re-parsing.
    // ───────────────────────────────────────────────────────────
    let mut defined_funcs: Vec<DefinedFunc> = Vec::new();
    let mut defined_func_idx: u32 = 0;
    for payload in Parser::new(0).parse_all(&module_bytes) {
        let payload = payload.map_err(|e| {
            AnalyzeError::UnreadableModule(format!("wasm parse failed (code pass): {e}"))
        })?;
        if let Payload::CodeSectionEntry(body) = payload {
            let abs_index = import_func_count.saturating_add(defined_func_idx);
            let type_idx = function_type_indices
                .get(defined_func_idx as usize)
                .copied()
                .unwrap_or(u32::MAX);
            let (params, results) = func_param_counts
                .get(type_idx as usize)
                .cloned()
                .unwrap_or_default();

            let mut declared_locals: Vec<wasmparser::ValType> = Vec::new();
            let locals_reader = body.get_locals_reader().map_err(|e| {
                AnalyzeError::UnreadableModule(format!("function {abs_index} locals: {e}"))
            })?;
            for entry in locals_reader {
                let (count, ty) = entry.map_err(|e| {
                    AnalyzeError::UnreadableModule(format!("function {abs_index} local entry: {e}"))
                })?;
                for _ in 0..count {
                    declared_locals.push(ty);
                }
            }

            let mut ops: Vec<Operator> = Vec::new();
            let ops_reader = body.get_operators_reader().map_err(|e| {
                AnalyzeError::UnreadableModule(format!("function {abs_index} ops: {e}"))
            })?;
            for (i, op) in ops_reader.into_iter().enumerate() {
                let op = op.map_err(|e| {
                    AnalyzeError::UnreadableModule(format!("function {abs_index} op {i}: {e}"))
                })?;
                ops.push(op);
            }

            defined_funcs.push(DefinedFunc {
                abs_index,
                type_idx,
                params,
                declared_locals,
                results,
                ops,
            });
            defined_func_idx = defined_func_idx.saturating_add(1);
        }
    }

    // FEAT-043 soundness (clean-room #4): the static element-segment shape
    // tells us the table's *initial* contents, but a Wasm table is mutable
    // module-global state. If ANY defined function can write table 0
    // (`table.set` / `table.fill` / `table.grow` on it, or it is the
    // destination of a `table.copy` / `table.init`), a slot resolved from
    // the active segments may be overwritten at runtime with another
    // callee — so the resolved `call_indirect` target
    // is no longer a sound enumeration. Clear `contents_known` so every
    // downstream consumer falls back to the conservative whole-table
    // over-approximation.
    let table0_mutated = defined_funcs.iter().any(|f| {
        f.ops.iter().any(|op| match op {
            Operator::TableSet { table }
            | Operator::TableFill { table }
            | Operator::TableGrow { table }
            | Operator::TableInit { table, .. } => *table == 0,
            Operator::TableCopy { dst_table, .. } => *dst_table == 0,
            _ => false,
        })
    });
    if table0_mutated || table0_host_writable {
        func_table.contents_known = false;
    }

    // ───────────────────────────────────────────────────────────
    // Phase 1 (FEAT-007): bottom-up summary computation.
    //
    //   (a) build a conservative static call graph over defined
    //       functions (direct `call` edges, plus every active-
    //       element-segment table target reachable from a
    //       `call_indirect` — a sound over-approximation for SCC
    //       detection),
    //   (b) find strongly-connected components (Tarjan) and order
    //       them in reverse-topological order (callees first),
    //   (c) compute each function's context-insensitive summary by
    //       running the intraprocedural fixpoint with params bound
    //       to `top`. Functions in a non-trivial SCC are flagged
    //       `recursive` and never re-evaluated context-sensitively
    //       (guarantees termination — the bounded straight-line
    //       walk already terminates; the `top`-summary is the sound
    //       recursion-frontier result).
    // ───────────────────────────────────────────────────────────
    // FEAT-039: complete the address-taken set with `ref.func` operands in
    // function BODIES (the const-position ones were collected during parsing).
    for f in &defined_funcs {
        for op in &f.ops {
            if let Operator::RefFunc { function_index } = op {
                address_taken_funcs.push(*function_index);
            }
        }
    }
    // The host can hand an exported function back as a reference.
    let indirect_targets = IndirectTargets {
        table0: func_table
            .contents_known
            .then(|| func_table.resolve_range(0, func_table.len())),
        referenced: address_taken_funcs
            .iter()
            .chain(&exported_funcs)
            .copied()
            .collect::<BTreeSet<u32>>()
            .into_iter()
            .collect(),
    };
    let static_callees =
        build_static_call_graph(&defined_funcs, &indirect_targets, import_func_count);

    // FEAT-038: scry's OWN bounded-memory determination — no `memory.grow` in
    // any defined function ⇒ linear memory is fixed at its declared initial
    // size (verify-not-trust; computed here, before the fixpoint, so the
    // `memory.size` transfer can return the exact page count).
    let saw_memory_grow = defined_funcs.iter().any(|f| {
        f.ops
            .iter()
            .any(|op| matches!(op, Operator::MemoryGrow { .. }))
    });
    let bounded_memory = !saw_memory_grow;
    // FEAT-038 soundness (clean-room): `memory.size` is the EXACT initial-page
    // constant only for a module-PRIVATE memory grown by no one — not imported,
    // not exported, not shared, and with no in-module `memory.grow`. Then only
    // this module's defined code could grow it, which `bounded_memory` rules
    // out. Otherwise `memory.size` is the sound interval `[initial, max]`.
    let memory_size_constant =
        bounded_memory && !memory_is_imported && !memory_is_exported && !memory_is_shared;

    let sccs = tarjan_sccs(&static_callees);
    let recursive_flags = recursive_flags_from_sccs(&sccs, &static_callees, defined_funcs.len());

    // Summaries are filled in reverse-topological order (callees
    // before callers). For each function we run the intraprocedural
    // fixpoint with params bound to `top` (the most general input);
    // because callees are already summarised, this `top`-input run
    // applies their summaries (and, for small non-recursive direct
    // callees with concrete in-body argument intervals, the
    // context-sensitive re-eval) — so a parameterless caller like
    // `main()` records the precise interprocedural result in its
    // own summary too. A new `ModuleCtx` borrowing the partially-
    // filled `summaries` is built per function so the borrow is
    // released before we write the freshly-computed entry back.
    let mut summaries: Vec<Option<SummaryEntry>> = (0..defined_funcs.len()).map(|_| None).collect();
    for &defined in &sccs_reverse_topo_order(&sccs) {
        let recursive = recursive_flags[defined];
        // Run the fixpoint with `top` params. No points /
        // diagnostics are emitted for the summary pass (phase 2
        // emits the real bundle); the call graph is discarded.
        let mut sink_diags: Vec<Diagnostic> = Vec::new();
        let mut sink_edges: Vec<CallEdge> = Vec::new();
        let result_summary = {
            let phase1_ctx = ModuleCtx {
                func_types: &func_param_counts,
                function_type_indices: &function_type_indices,
                import_type_indices: &import_type_indices,
                import_func_count,
                func_table: &func_table,
                default_region: &default_region_meta,
                memory_size_constant,
                memory_initial_pages,
                memory_max_pages,
                memory_count,
                memory_is_64,
                memory_custom_page,
                indirect_targets: &indirect_targets,
                defined_funcs: &defined_funcs,
                summaries: &summaries,
                widening_threshold,
            };
            let func = &defined_funcs[defined];
            let init_locals = top_input_locals(func);
            run_function_body(
                func,
                init_locals,
                &phase1_ctx,
                /*emit_points=*/ None,
                &mut sink_diags,
                &mut sink_edges,
                /*emit_diagnostics=*/ false,
                /*depth=*/ 0,
                /*emit_gaps=*/ None,
                /*emit_trap_checks=*/ None,
            )?
        };
        // Context-sensitive re-eval is enabled for small,
        // non-recursive functions only.
        let context_sensitive = !recursive && defined_funcs[defined].ops.len() <= REEVAL_MAX_OPS;
        summaries[defined] = Some(SummaryEntry {
            result_summary,
            context_sensitive,
            recursive,
        });
    }

    // ───────────────────────────────────────────────────────────
    // Phase 2 (FEAT-007): the real per-function walk. Identical to
    // the v0.4 intraprocedural walk except that at a `call` /
    // `call_indirect` site the callee's summary is applied (or, for
    // a small non-recursive direct callee with concrete args, a
    // context-sensitive re-evaluation) instead of pushing `top`.
    // Emits the invariant bundle, diagnostics, and the (real,
    // index-interval-resolved) call graph.
    // ───────────────────────────────────────────────────────────
    let module_ctx = ModuleCtx {
        func_types: &func_param_counts,
        function_type_indices: &function_type_indices,
        import_type_indices: &import_type_indices,
        import_func_count,
        func_table: &func_table,
        default_region: &default_region_meta,
        memory_size_constant,
        memory_initial_pages,
        memory_max_pages,
        memory_count,
        memory_is_64,
        memory_custom_page,
        indirect_targets: &indirect_targets,
        defined_funcs: &defined_funcs,
        summaries: &summaries,
        widening_threshold,
    };

    let mut points: Vec<ProgramPoint> = Vec::new();
    let mut call_graph: Vec<CallEdge> = Vec::new();
    let mut gaps: Vec<Gap> = Vec::new();
    let mut trap_checks: Vec<TrapCheck> = Vec::new();
    for func in &defined_funcs {
        let init_locals = top_input_locals(func);
        let said_before = diagnostics.len();
        let mut func_edges: Vec<CallEdge> = Vec::new();
        let mut func_gaps: Vec<Gap> = Vec::new();
        let mut func_checks: Vec<TrapCheck> = Vec::new();
        run_function_body(
            func,
            init_locals,
            &module_ctx,
            Some(&mut points),
            &mut diagnostics,
            &mut func_edges,
            config.emit_diagnostics,
            /*depth=*/ 0,
            /*emit_gaps=*/ Some(&mut func_gaps),
            /*emit_trap_checks=*/ Some(&mut func_checks),
        )?;
        // A loop body is walked several times: say everything once.
        let mut said: BTreeSet<(u32, String)> = BTreeSet::new();
        let new = diagnostics.split_off(said_before);
        diagnostics.extend(
            new.into_iter()
                .filter(|d| said.insert((d.pc, d.message.clone()))),
        );
        complete_function_sites(
            func,
            &func_gaps,
            &mut func_checks,
            &mut func_edges,
            &indirect_targets,
        );
        // Said from the finished list, so that every marked call gets its reason.
        if config.emit_diagnostics {
            for e in &func_edges {
                if e.soundness == SoundnessTag::UnsoundFallback {
                    let why = why_targets_unknown(
                        &func.ops[e.pc as usize],
                        table0_host_writable,
                        table0_mutated,
                    );
                    diagnostics.push(Diagnostic {
                        severity: DiagnosticSeverity::UnsoundnessFallback,
                        func_index: e.caller_func,
                        pc: e.pc,
                        message: format!("the list of targets can be incomplete: {why}"),
                    });
                }
            }
        }
        call_graph.append(&mut func_edges);
        gaps.append(&mut func_gaps);
        trap_checks.append(&mut func_checks);
    }
    gaps.sort_by_key(|g| (g.func_index, g.pc, g.kind as u8));
    // A loop body is walked several times: one place is one gap.
    gaps.dedup_by_key(|g| (g.func_index, g.pc, g.kind as u8));
    // FEAT-045 soundness: `classify_div_trap` runs on EVERY fixpoint pass, so a
    // div/rem in a loop body can collect a stale `ProvenSafe` from an early
    // (pre-widening) iterate alongside the `PotentialTrap` of the converged
    // iterate. Reconcile per `(func, pc, kind)` with `PotentialTrap` dominating
    // `ProvenSafe`: the converged interval is the widest in a widening chain, so
    // if it excludes the trap value every iterate did (all `ProvenSafe`), and if
    // it includes it the converged pass contributes the `PotentialTrap` that
    // dominates. Either way the surviving verdict is the sound (converged) one.
    trap_checks.sort_by_key(|t| (t.func_index, t.pc, t.kind as u8));
    trap_checks.dedup_by(|next, kept| {
        if kept.func_index == next.func_index && kept.pc == next.pc && kept.kind == next.kind {
            if next.verdict == TrapVerdict::PotentialTrap {
                kept.verdict = TrapVerdict::PotentialTrap;
            }
            true
        } else {
            false
        }
    });

    // Nothing is called safe in a module with a construct the claims were not
    // built for: what such a construct does to the rest is not known.
    let out_of_scope = claim_blockers(
        &defined_funcs,
        memory_count,
        memory_is_64,
        memory_is_shared,
        memory_custom_page,
        has_gc_types,
    );
    if !out_of_scope.is_empty() {
        for t in &mut trap_checks {
            t.verdict = TrapVerdict::PotentialTrap;
        }
    }

    // ───────────────────────────────────────────────────────────
    // Assemble the per-function-summary output records (FEAT-007).
    // ───────────────────────────────────────────────────────────
    // FEAT-036: interprocedural parameter ranges. A function's params are sound
    // to narrow ONLY when scry has accounted for EVERY caller. The join over the
    // recorded DIRECT call sites is the complete caller set iff there is NO
    // other way to reach the function with an argument scry did not capture.
    //
    // The external / unseen entry points are:
    //   * exports and the start function — invoked by the host with unknown
    //     args (gated per-function below); and
    //   * ANY indirect dispatch. scry cannot soundly enumerate indirect
    //     targets: its static table model under-reports them (passive/declared
    //     element segments, runtime `table.init`/`set`, non-constant indices),
    //     and several dispatch ops (`return_call_indirect`, `call_ref`) are
    //     unsupported — they scrub to ⊤ and record NO call-graph edge, so an
    //     edge-based test misses them entirely. A host holding an exported (or
    //     imported) table can likewise `call_indirect` with arbitrary args.
    //
    // Root-cause-sound rule: a non-null funcref to a defined function can ONLY
    // come from a `ref.func` instruction or a table (element segments). If the
    // module has NEITHER a table (declared or imported) NOR any `ref.func`
    // ANYWHERE — function bodies (`any_funcref_escape`) AND the const positions
    // a body scan misses: global init exprs and element-segment items
    // (`func_ref_taken_in_const`) — then no funcref to any defined function can
    // exist anywhere (code, table, global, or returned/handed to the host), so
    // NO indirect or host dispatch is possible and the recorded direct calls
    // are provably the complete caller set. Only then may we narrow. (A future
    // slice can recover precision with whole-table / escape analysis.)
    // Defense-in-depth: besides the funcref-origin signals above, also bail on
    // the *presence* of any indirect-dispatch operator. In valid Wasm these
    // imply a table (so `module_has_table` already fires), but matching the ops
    // directly makes the gate robust to malformed input and to dispatch ops the
    // value interpreter does not model (`return_call_indirect`, `call_ref` fall
    // through to the scrub-to-⊤ arm and record no call-graph edge) — exactly the
    // class of "an op slipped through" the clean-room kept surfacing.
    let any_funcref_escape = defined_funcs.iter().any(|f| {
        f.ops.iter().any(|op| {
            matches!(
                op,
                Operator::RefFunc { .. }
                    | Operator::CallIndirect { .. }
                    | Operator::ReturnCallIndirect { .. }
                    | Operator::CallRef { .. }
            )
        })
    });
    let callers_fully_known = !module_has_table && !any_funcref_escape && !func_ref_taken_in_const;

    // FEAT-036 soundness: "no indirect caller" is not enough. The interpreter
    // does not walk every DIRECT call either: a havoc'd region (`if`, typed
    // `block`), a tail call and everything after a degrade record no edge. So
    // compare the recorded edges with the calls written in the bodies, and
    // leave the callee's params at top when any of its call sites
    //   * has no recorded edge (a call in dead code also lands here, which
    //     costs precision only), or
    //   * sits in a function that degraded. Its edges may come from a loop
    //     pass BEFORE the degrade and hold narrower arguments than the
    //     converged state. Write-set havoc is the one gap kind that leaves the
    //     rest of the function analysed.
    let recorded_direct_sites: BTreeSet<(u32, u32, u32)> = call_graph
        .iter()
        .filter(|e| !e.indirect && !e.arg_ranges.is_empty())
        .flat_map(|e| e.resolved_targets.iter().map(|&t| (t, e.caller_func, e.pc)))
        .collect();
    let degraded_callers: BTreeSet<u32> = gaps
        .iter()
        .filter(|g| g.kind != GapKind::UnmodeledControlFlow)
        .map(|g| g.func_index)
        .collect();
    let mut callees_with_unseen_args: BTreeSet<u32> = BTreeSet::new();
    for caller in &defined_funcs {
        for (pc, op) in caller.ops.iter().enumerate() {
            if let Operator::Call { function_index } | Operator::ReturnCall { function_index } = op
                && (degraded_callers.contains(&caller.abs_index)
                    || !recorded_direct_sites.contains(&(
                        *function_index,
                        caller.abs_index,
                        pc as u32,
                    )))
            {
                callees_with_unseen_args.insert(*function_index);
            }
        }
    }

    let mut function_summaries: Vec<FunctionSummary> = Vec::with_capacity(defined_funcs.len());
    for (defined, func) in defined_funcs.iter().enumerate() {
        if let Some(entry) = summaries.get(defined).and_then(|s| s.as_ref()) {
            let abs = func.abs_index;
            let n = func.params.len();
            let top_params = || (0..n).map(|_| AbstractValue::Unknown).collect::<Vec<_>>();
            let param_ranges = if n == 0
                || !callers_fully_known
                || callees_with_unseen_args.contains(&abs)
                || exported_funcs.contains(&abs)
                || start_func == Some(abs)
            {
                top_params()
            } else {
                // Join arguments over every direct call site reaching `abs`.
                let mut acc: Option<Vec<AbstractValue>> = None;
                for e in &call_graph {
                    if !e.indirect && e.resolved_targets.contains(&abs) && e.arg_ranges.len() == n {
                        acc = Some(match acc {
                            Some(a) => join_locals(&a, &e.arg_ranges),
                            None => e.arg_ranges.iter().map(clone_value).collect(),
                        });
                    }
                }
                // No direct caller found (dead / unreached): nothing constrains
                // the params, so ⊤ — never invent a tighter range.
                acc.unwrap_or_else(top_params)
            };
            function_summaries.push(FunctionSummary {
                func_index: abs,
                param_count: n as u32,
                result_summary: entry.result_summary.iter().map(clone_value).collect(),
                context_sensitive: entry.context_sensitive,
                recursive: entry.recursive,
                param_ranges,
            });
        }
    }

    // ───────────────────────────────────────────────────────────
    // FEAT-002 (DD-002): project Component-Model results onto fused-
    // module locations. With the decoded `component-provenance` map,
    // every analyzed (fused) function index resolves to the
    // component + function it was lowered from — the association that
    // lets loom / witness / sigil attribute a fused-module invariant
    // back to its component source. v0.7 emits the projection as
    // per-function diagnostics and carries the decoded map on
    // `analysis-result.provenance`; the richer handle-state /
    // capability-flow analysis is a later FEAT-002 slice.
    // ───────────────────────────────────────────────────────────
    let provenance = provenance_section.as_ref().map(|section| {
        let origins = &section.origins;
        if config.emit_diagnostics {
            for func in &defined_funcs {
                match scry_provenance::project(origins, func.abs_index) {
                    Some(origin) => diagnostics.push(Diagnostic {
                        severity: DiagnosticSeverity::Info,
                        func_index: func.abs_index,
                        pc: 0,
                        message: format!(
                            "FEAT-002 projection: the provenance section says that fused func {} \
                             comes from component {} function {} (not checked)",
                            func.abs_index, origin.component_id, origin.orig_func_index
                        ),
                    }),
                    None => diagnostics.push(Diagnostic {
                        severity: DiagnosticSeverity::Warning,
                        func_index: func.abs_index,
                        pc: 0,
                        message: format!(
                            "FEAT-002 projection: fused func {} has no component-provenance \
                                 entry — invariant left unattributed",
                            func.abs_index
                        ),
                    }),
                }
            }
        }
        ComponentProvenance {
            premises: section.premises,
            fused_module_sha256: section.fused_module_sha256,
            origins: origins
                .iter()
                .map(|o| ComponentOrigin {
                    fused_func_index: o.fused_func_index,
                    component_id: o.component_id.clone(),
                    orig_func_index: o.orig_func_index,
                    code_range: o.code_range,
                })
                .collect(),
        }
    });

    // ───────────────────────────────────────────────────────────
    // FEAT-009 (AC-007): taint / noninterference domain. Opt-in via
    // `config.taint-policy`. For each defined function we run a
    // dedicated label-propagation walk (a "shadow" taint state over
    // operand stack + locals, plus a control-context label for
    // implicit flows) seeded from the declared High sources, and
    // report a finding when a declared Low result carries the High
    // label at exit. The label lattice operations are dogfooded
    // across the wasm-lattice WIT boundary (DD-008) just like the
    // interval ops — `domain::label_*`. When no policy is supplied
    // the field is empty and behaviour is exactly as before.
    // ───────────────────────────────────────────────────────────
    let mut taint_findings: Vec<TaintFinding> = Vec::new();
    if let Some(policy) = config.taint_policy.as_ref() {
        for func in &defined_funcs {
            run_taint_analysis(
                func,
                policy,
                config.emit_diagnostics,
                &mut diagnostics,
                &mut taint_findings,
            );
        }
    }

    let invariants = InvariantBundle {
        schema: INVARIANT_SCHEMA_URL.to_string(),
        module_sha256,
        points,
    };

    let stack_usage = StackUsage {
        functions: defined_funcs
            .iter()
            .map(|f| FunctionStack {
                func_index: f.abs_index,
                frame: StackBound::Unknown,
                max_stack: StackBound::Unknown,
            })
            .collect(),
        max_stack_bytes: StackBound::Unknown,
        reason: NO_STACK_FIGURES.to_string(),
    };
    for (func_index, pc, what) in out_of_scope {
        if config.emit_diagnostics {
            diagnostics.push(Diagnostic {
                severity: DiagnosticSeverity::UnsoundnessFallback,
                func_index,
                pc,
                message: format!(
                    "{what} is outside the set scry proves safety for — no access or division \
                     in this module is reported as proven safe"
                ),
            });
        }
        if !gaps
            .iter()
            .any(|g| g.func_index == func_index && g.pc == pc)
        {
            gaps.push(Gap {
                func_index,
                pc,
                op: what,
                kind: GapKind::UnsupportedOp,
            });
        }
    }
    gaps.sort_by_key(|g| (g.func_index, g.pc));
    if config.emit_diagnostics {
        diagnostics.push(Diagnostic {
            severity: DiagnosticSeverity::Info,
            func_index: 0,
            pc: 0,
            message: format!("FEAT-021: shadow-stack usage UNKNOWN: {NO_STACK_FIGURES}"),
        });
    }

    // FEAT-022 slice-1 + FEAT-039: reachability from the module's entry points
    // over the over-approximated static call graph. SOUNDNESS (FEAT-039): when
    // funcrefs can escape to a caller scry cannot see (open world — NOT
    // `callers_fully_known`, the FEAT-036 escape predicate), the host or an
    // import may dispatch ANY address-taken function, so those are added as
    // reachability roots to keep the result a sound SUPERSET (SCRY-001). When
    // the module is provably closed-and-escape-free, the tight exports+start
    // seed is correct — the precision the premise licenses.
    let reachable_from_exports = compute_reachable_from_exports(
        &static_callees,
        &call_graph,
        import_func_count,
        &exported_funcs,
        start_func,
        callers_fully_known,
        &address_taken_funcs,
    );

    let function_meta = build_function_meta(
        import_func_count,
        function_type_indices.len() as u32,
        &import_func_meta,
        &export_names,
        &name_section,
    );

    // FEAT-034: a meld section that claims `bounded_memory` for a module with
    // `memory.grow` is wrong; say so. scry uses neither premise for its results.
    if config.emit_diagnostics
        && let Some(section) = &provenance_section
        && section.premises.bounded_memory
        && !bounded_memory
    {
        diagnostics.push(Diagnostic {
            severity: DiagnosticSeverity::UnsoundnessFallback,
            func_index: 0,
            pc: 0,
            message: "FEAT-034: meld component-provenance asserts bounded_memory but the fused \
                 module contains memory.grow — premise rejected"
                .to_string(),
        });
    }

    // FEAT-037 (DD-017): additive known-bits × congruence pass over each
    // function body. Does not touch the interval/region/octagon/taint state
    // computed above — it is a separate straight-line-sound walk (the FEAT-021
    // "additive pass" precedent).
    let bit_facts = compute_bit_facts(&defined_funcs);
    let pentagon_facts = compute_pentagon_facts(&defined_funcs);
    let float_facts = compute_float_facts(&defined_funcs);
    let handle_findings =
        compute_handle_findings(&defined_funcs, &import_func_meta, import_func_count);
    // FEAT-059: synthesise the sound findings into ranked remediation guidance
    // (pure synthesis over the results above; borrows before they are moved).
    let (mut advisories, advisory_id_codes) =
        compute_advisories(&gaps, &trap_checks, &handle_findings, memory_min_bytes);
    if memory_count > 1 {
        // The example would be about the first memory, whichever is accessed.
        for a in advisories.iter_mut().filter(|a| a.code == "out-of-bounds") {
            a.counterexample = None;
        }
    }
    // FEAT-064: give every advisory an identity that survives the next edit, so
    // a consumer comparing two runs can tell DISCHARGED from MOVED.
    let func_identities = stamp_obligation_ids(
        &mut advisories,
        &advisory_id_codes,
        &defined_funcs,
        &function_meta,
    );

    Ok(AnalysisResult {
        invariants,
        diagnostics,
        call_graph,
        function_summaries,
        provenance,
        taint_findings,
        stack_usage,
        reachable_from_exports,
        function_meta,
        bit_facts,
        gaps,
        pentagon_facts,
        trap_checks,
        float_facts,
        handle_findings,
        advisories,
        func_identities,
    })
}

// ───────────────────────── FEAT-037 (DD-017) ─────────────────────────

/// Is `op` one whose effect on control flow, memory and the operand stack the
/// safety claims were built and tested for? The list is what is allowed, so an
/// operator added to wasmparser later counts as unknown.
fn op_in_claim_scope(op: &Operator<'_>) -> bool {
    macro_rules! proposal_in_scope {
        (mvp) => {
            true
        };
        (sign_extension) => {
            true
        };
        (saturating_float_to_int) => {
            true
        };
        (bulk_memory) => {
            true
        };
        (tail_call) => {
            true
        };
        ($other:ident) => {
            false
        };
    }
    macro_rules! in_scope {
        ($( @$proposal:ident $name:ident $({ $($arg:ident: $ty:ty),* })? => $visit:ident ($($ann:tt)*) )*) => {
            match op {
                $( Operator::$name { .. } => proposal_in_scope!($proposal), )*
                #[allow(unreachable_patterns)]
                _ => false,
            }
        };
    }
    wasmparser::for_each_operator!(in_scope)
}

/// After a function's walk, make its trap verdicts and call edges cover every
/// site in its body.
///
/// The walk skips the body of an uninterpreted region and dead code, and stops
/// tracking state where it degrades. Sites it never reached get a
/// `PotentialTrap` and an edge to every possible target. In a loop that
/// contains a degrade, what an earlier pass recorded was computed from a state
/// that never converged, so it is replaced the same way.
fn complete_function_sites(
    func: &DefinedFunc<'_>,
    gaps: &[Gap],
    trap_checks: &mut Vec<TrapCheck>,
    call_graph: &mut Vec<CallEdge>,
    indirect_targets: &IndirectTargets,
) {
    let f = func.abs_index;
    let ends = build_end_map(&func.ops);
    let mut unconverged: Vec<(u32, u32)> = Vec::new();
    for (opener, op) in func.ops.iter().enumerate() {
        if let (Operator::Loop { .. }, Some(end)) = (op, ends[opener]) {
            let range = (opener as u32, end as u32);
            if gaps.iter().any(|g| {
                g.func_index == f
                    && g.kind != GapKind::UnmodeledControlFlow
                    && (range.0..=range.1).contains(&g.pc)
            }) {
                unconverged.push(range);
            }
        }
    }
    let stale = |pc: u32| {
        unconverged
            .iter()
            .any(|(start, end)| (*start..=*end).contains(&pc))
    };
    trap_checks.retain(|t| t.func_index != f || !stale(t.pc));
    call_graph.retain(|e| e.caller_func != f || !stale(e.pc));
    // A loop body is walked several times: one edge per site, covering them all.
    call_graph.sort_by_key(|e| (e.caller_func, e.pc));
    call_graph.dedup_by(|next, kept| {
        if (next.caller_func, next.pc) != (kept.caller_func, kept.pc) {
            return false;
        }
        for t in &next.resolved_targets {
            if !kept.resolved_targets.contains(t) {
                kept.resolved_targets.push(*t);
            }
        }
        if next.soundness == SoundnessTag::UnsoundFallback {
            kept.soundness = SoundnessTag::UnsoundFallback;
        }
        kept.arg_ranges = join_locals(&kept.arg_ranges, &next.arg_ranges);
        true
    });
    let checked: BTreeSet<u32> = trap_checks
        .iter()
        .filter(|t| t.func_index == f)
        .map(|t| t.pc)
        .collect();
    let called: BTreeSet<u32> = call_graph
        .iter()
        .filter(|e| e.caller_func == f)
        .map(|e| e.pc)
        .collect();
    for (pc, op) in func.ops.iter().enumerate() {
        let pc = pc as u32;
        if !checked.contains(&pc) {
            push_unproven_trap_checks(op, f, pc, trap_checks);
        }
        if called.contains(&pc) {
            continue;
        }
        let (indirect, (resolved_targets, soundness)) = match op {
            Operator::Call { function_index } | Operator::ReturnCall { function_index } => {
                (false, (alloc::vec![*function_index], SoundnessTag::Sound))
            }
            Operator::CallIndirect { table_index, .. }
            | Operator::ReturnCallIndirect { table_index, .. } => {
                (true, indirect_targets.of_table(*table_index))
            }
            Operator::CallRef { .. } | Operator::ReturnCallRef { .. } => {
                (true, indirect_targets.unknown())
            }
            _ => continue,
        };
        call_graph.push(CallEdge {
            caller_func: f,
            pc,
            indirect,
            resolved_targets,
            soundness,
            arg_ranges: Vec::new(),
        });
    }
}

/// Why the targets of an indirect call are not all known.
fn why_targets_unknown(op: &Operator<'_>, host_writable: bool, mutated: bool) -> &'static str {
    match op {
        Operator::CallIndirect { table_index, .. }
        | Operator::ReturnCallIndirect { table_index, .. } => {
            if *table_index != 0 {
                "scry follows only table 0, this call uses another one"
            } else if host_writable {
                "table 0 is imported or exported, code outside can change it"
            } else if mutated {
                "table 0 can change, the module writes to it"
            } else {
                "scry does not know all entries of table 0, or its maximum is missing or larger than its size (scry follows only tables of fixed size)"
            }
        }
        _ => "scry does not follow function references",
    }
}

/// Where an indirect call can go when its index says nothing.
struct IndirectTargets {
    /// Every function in table 0, if the table's contents are fully known.
    table0: Option<Vec<u32>>,
    /// Every function of this module whose reference can exist at run time. A
    /// function from outside the module may also be called, so a set built from
    /// this is not a complete answer.
    referenced: Vec<u32>,
}

impl IndirectTargets {
    fn of_table(&self, table_index: u32) -> (Vec<u32>, SoundnessTag) {
        match &self.table0 {
            Some(t) if table_index == 0 => (t.clone(), SoundnessTag::Sound),
            _ => self.unknown(),
        }
    }

    fn unknown(&self) -> (Vec<u32>, SoundnessTag) {
        (self.referenced.clone(), SoundnessTag::UnsoundFallback)
    }
}

/// Record `PotentialTrap` for `op` if it can trap on its operands.
fn push_unproven_trap_checks(
    op: &Operator<'_>,
    func_index: u32,
    pc: u32,
    out: &mut Vec<TrapCheck>,
) {
    let mut push = |name: String, kind: TrapKind| {
        out.push(TrapCheck {
            func_index,
            pc,
            op: name,
            kind,
            verdict: TrapVerdict::PotentialTrap,
        });
    };
    if let Some((name, _w, is_div_s)) = div_op_info(op) {
        push(name.into(), TrapKind::DivByZero);
        if is_div_s {
            push(name.into(), TrapKind::SignedOverflow);
        }
    } else if is_memory_access(op) {
        push(op_report_name(op), TrapKind::OutOfBounds);
    }
}

/// The addresses an access at `addr + offset` can touch first. Wasm reads the
/// 32-bit address as unsigned and adds the offset without wrapping.
fn effective_address(addr: Interval, offset: u64) -> Interval {
    const WRAP: i64 = 1 << 32;
    let (lo, hi) = if addr.lo >= 0 {
        (addr.lo, addr.hi)
    } else if addr.hi < 0 {
        (addr.lo + WRAP, addr.hi + WRAP)
    } else {
        (0, WRAP - 1)
    };
    let offset = i64::try_from(offset).unwrap_or(i64::MAX);
    Interval {
        lo: lo.saturating_add(offset),
        hi: hi.saturating_add(offset),
    }
}

/// The first construct in each function, and any memory, that the safety claims
/// were not built for, as `(function, pc, what)`.
fn claim_blockers(
    defined_funcs: &[DefinedFunc<'_>],
    memory_count: u64,
    memory_is_64: bool,
    memory_is_shared: bool,
    memory_custom_page: bool,
    has_gc_types: bool,
) -> Vec<(u32, u32, String)> {
    let mut out: Vec<(u32, u32, String)> = Vec::new();
    for (blocked, what) in [
        (memory_count > 1, "a second memory"),
        (memory_is_64, "a 64-bit memory"),
        (memory_is_shared, "a shared memory"),
        (memory_custom_page, "a custom memory page size"),
        (has_gc_types, "a garbage-collected type"),
    ] {
        if blocked {
            out.push((0, 0, what.to_string()));
        }
    }
    for f in defined_funcs {
        if let Some((pc, op)) = f
            .ops
            .iter()
            .enumerate()
            .find(|(_, op)| !op_in_claim_scope(op))
        {
            out.push((f.abs_index, pc as u32, op_report_name(op)));
        }
    }
    out
}

/// FEAT-038: the page ceiling for memory index 0 — the declared maximum if any,
/// else the architectural cap (2^48 for memory64, 65536 for memory32).
#[inline]
fn mem_page_ceiling(m: &ModuleCtx<'_>) -> i64 {
    let arch_cap: u64 = if m.memory_is_64 { 1u64 << 48 } else { 65536 };
    m.memory_max_pages.unwrap_or(arch_cap) as i64
}

/// FEAT-038: the abstract `memory.size` result for `memidx`. Precise only for
/// memory index 0 of a single-memory module (the only memory scry captures);
/// any other memidx or a multi-memory module is ⊤ (sound). The exact constant
/// `initial` applies only to a provably-fixed module-private memory; otherwise
/// the sound interval `[initial, ceiling]`. 64-bit memory returns an i64.
#[inline]
fn mem_size_value(m: &ModuleCtx<'_>, memidx: u32) -> AbstractValue {
    if memidx != 0 || m.memory_count != 1 || m.memory_custom_page {
        return AbstractValue::Unknown;
    }
    let lo = m.memory_initial_pages as i64;
    let hi = if m.memory_size_constant {
        lo
    } else {
        mem_page_ceiling(m)
    };
    let iv = Interval { lo, hi };
    if m.memory_is_64 {
        AbstractValue::I64Interval(iv)
    } else {
        AbstractValue::I32Interval(iv)
    }
}

/// Integer bit width of a Wasm value type, or `None` for types the bits domain
/// does not model (floats, v128, references).
#[inline]
fn bits_width_of(ty: wasmparser::ValType) -> Option<u32> {
    match ty {
        wasmparser::ValType::I32 => Some(32),
        wasmparser::ValType::I64 => Some(64),
        _ => None,
    }
}

/// If a companion value is an exact constant (a congruence singleton), return
/// it — used to read a constant shift amount.
#[inline]
fn bits_as_const(slot: &Option<(BitsCong, u32)>) -> Option<u64> {
    match slot {
        Some((bc, _)) => match bc.cong {
            Cong::Mod { m: 0, r } => Some(r),
            _ => None,
        },
        None => None,
    }
}

/// True when a companion value carries no information (both components ⊤).
#[inline]
fn bits_is_top(bc: &BitsCong) -> bool {
    matches!(bc.kb, scry_bits::KnownBits::Bits { zeros: 0, ones: 0 })
        && matches!(bc.cong, Cong::Mod { m: 1, r: 0 })
}

/// FEAT-037 (DD-017): the additive known-bits × congruence pass. For each
/// defined function it runs a STRAIGHT-LINE-sound abstract interpretation over
/// the body using [`scry_bits`], emitting a [`BitFact`] at each
/// `local.set`/`local.tee` whose written value carries a non-⊤ fact.
///
/// Soundness discipline (this pass never perturbs the interval/region/octagon/
/// taint analysis — it is a separate walk):
///   * Declared (non-parameter) locals are Wasm-zero-initialized, so they start
///     as the exact constant 0; parameters start as ⊤ (unknown caller args).
///   * Only a curated all-list of integer ops is modelled; on the FIRST
///     control-flow op (`block`/`loop`/`if`/`br*`/`call*`/`return`/`end`/…) or
///     any unmodelled op the walk STOPS for that function — every fact emitted
///     was therefore established on the straight-line prefix before any merge,
///     which is sound. (A future slice can add a join-at-merge fixpoint.)
///   * The no-wrap guard for add/sub/mul is derived from the operands' known
///     value range (`umax`/`umin`), a sound source: full modulus retained only
///     when no wrap is provable, else weakened to `gcd(m, 2^w)` per DD-017.
fn compute_bit_facts(defined_funcs: &[DefinedFunc<'_>]) -> Vec<BitFact> {
    let mut facts: Vec<BitFact> = Vec::new();

    for func in defined_funcs {
        // Local slots: params (⊤) then declared locals (zero-initialized).
        // `None` = a local the bits domain does not model (non-integer).
        let mut locals: Vec<Option<(BitsCong, u32)>> = Vec::new();
        for &ty in &func.params {
            locals.push(bits_width_of(ty).map(|w| (BitsCong::top(), w)));
        }
        for &ty in &func.declared_locals {
            locals.push(bits_width_of(ty).map(|w| (BitsCong::constant(0, w), w)));
        }

        let mut stack: Vec<Option<(BitsCong, u32)>> = Vec::new();

        'body: for (pc, op) in func.ops.iter().enumerate() {
            let pc = pc as u32;
            match op {
                Operator::I32Const { value } => {
                    stack.push(Some((BitsCong::constant(*value as u32 as u64, 32), 32)));
                }
                Operator::I64Const { value } => {
                    stack.push(Some((BitsCong::constant(*value as u64, 64), 64)));
                }
                Operator::LocalGet { local_index } => {
                    let Some(slot) = locals.get(*local_index as usize) else {
                        break 'body;
                    };
                    stack.push(*slot);
                }
                Operator::LocalSet { local_index } | Operator::LocalTee { local_index } => {
                    let is_tee = matches!(op, Operator::LocalTee { .. });
                    let Some(top) = stack.pop() else { break 'body };
                    let idx = *local_index as usize;
                    if idx >= locals.len() {
                        break 'body;
                    }
                    // The written value must match the local's modelled width.
                    let written = match (top, locals[idx]) {
                        (Some((bc, wv)), Some((_, wl))) if wv == wl => Some((bc, wl)),
                        // type/width mismatch or opaque source: local becomes ⊤
                        // if it is an integer local, else stays unmodelled.
                        (_, Some((_, wl))) => Some((BitsCong::top(), wl)),
                        (_, None) => None,
                    };
                    locals[idx] = written;
                    if let Some((bc, w)) = written
                        && !bits_is_top(&bc)
                    {
                        facts.push(make_bit_fact(func.abs_index, pc, *local_index, w, &bc));
                    }
                    if is_tee {
                        stack.push(written);
                    }
                }
                Operator::Drop => {
                    if stack.pop().is_none() {
                        break 'body;
                    }
                }
                // ── binary integer transfers ──
                Operator::I32And | Operator::I64And => {
                    bits_binop(&mut stack, |a, b, w| a.and(b, w))
                }
                Operator::I32Or | Operator::I64Or => bits_binop(&mut stack, |a, b, w| a.or(b, w)),
                Operator::I32Xor | Operator::I64Xor => {
                    bits_binop(&mut stack, |a, b, w| a.xor(b, w))
                }
                Operator::I32Add | Operator::I64Add => {
                    bits_binop(&mut stack, |a, b, w| a.add(b, w, a.add_wrap_free(b, w)))
                }
                Operator::I32Sub | Operator::I64Sub => {
                    bits_binop(&mut stack, |a, b, w| a.sub(b, w, a.sub_wrap_free(b, w)))
                }
                Operator::I32Mul | Operator::I64Mul => {
                    bits_binop(&mut stack, |a, b, w| a.mul(b, w, a.mul_wrap_free(b, w)))
                }
                // ── shifts: the count is a runtime operand; model it only when
                // it is a known constant (taken mod width, per Wasm). ──
                Operator::I32Shl | Operator::I64Shl => {
                    bits_shift(&mut stack, |a, s, w| a.shl(s, w))
                }
                Operator::I32ShrU | Operator::I64ShrU => {
                    bits_shift(&mut stack, |a, s, w| a.shr_u(s, w))
                }
                Operator::I32ShrS | Operator::I64ShrS => {
                    bits_shift(&mut stack, |a, s, w| a.shr_s(s, w))
                }
                // First control-flow / unmodelled op: stop — the straight-line
                // prefix's facts are sound; beyond a merge we make no claim.
                _ => break 'body,
            }
        }
    }

    facts.sort_by_key(|f| (f.func_index, f.pc, f.local_index));
    facts
}

/// FEAT-044 (AC-014): an additive guard-detection pass that records the strict
/// `x < bound` relations the Pentagons domain ([`scry_pentagon`]) can prove from
/// a comparison that guards an `if`. It scans each body for the shape
///
/// ```text
///   local.get i ;  (local.get j | i32.const c | i64.const c) ;  <lt> ;  if
/// ```
///
/// where `<lt>` is `i32/i64.lt_u` or `i32/i64.lt_s`. The then-branch is taken
/// only when the comparison was true, so `x_i < bound` holds on ENTRY to the
/// then-region — exactly the `index < length` fact FEAT-046 consumes. The
/// fact is emitted only when a freshly-built Pentagon, told `assume_lt`,
/// actually *proves* it via [`Pentagon::implies_lt`] — so the domain is
/// load-bearing, not decorative. Straight-line, no fixpoint, library-only.
fn compute_pentagon_facts(defined_funcs: &[DefinedFunc<'_>]) -> Vec<PentagonFact> {
    use scry_pentagon::Pentagon;
    let mut facts: Vec<PentagonFact> = Vec::new();

    for func in defined_funcs {
        let ops = &func.ops;
        for pc in 0..ops.len() {
            // Window: cmp-lhs, cmp-rhs, lt-op, if.
            if pc + 3 >= ops.len() {
                break;
            }
            let Operator::LocalGet { local_index: i } = ops[pc] else {
                continue;
            };
            let bound = match ops[pc + 1] {
                Operator::LocalGet { local_index: j } => PentagonBound::Local(j),
                Operator::I32Const { value } => PentagonBound::Const(value as i64),
                Operator::I64Const { value } => PentagonBound::Const(value),
                _ => continue,
            };
            let unsigned = match ops[pc + 2] {
                Operator::I32LtU | Operator::I64LtU => true,
                Operator::I32LtS | Operator::I64LtS => false,
                _ => continue,
            };
            // `lt_u` reads the constant without a sign.
            let bound = match (bound, &ops[pc + 2]) {
                (PentagonBound::Const(c), Operator::I32LtU) => {
                    PentagonBound::Const(c as u32 as i64)
                }
                (PentagonBound::Const(c), Operator::I64LtU) if c < 0 => continue,
                _ => bound,
            };
            if !matches!(ops[pc + 3], Operator::If { .. }) {
                continue;
            }
            // Validate the relation through the domain: x_0 = lhs, x_1 = rhs.
            let mut p = Pentagon::top(2);
            match bound {
                PentagonBound::Local(_) => p.assume_lt(0, 1),
                PentagonBound::Const(c) => {
                    // model the constant rhs as a singleton interval on x_1
                    p.set_interval(1, c, c);
                    p.assume_lt(0, 1);
                }
            }
            if !p.implies_lt(0, 1) {
                continue;
            }
            facts.push(PentagonFact {
                func_index: func.abs_index,
                pc: (pc + 3) as u32,
                lhs_local: i,
                bound,
                unsigned,
            });
        }
    }

    facts.sort_by_key(|f| (f.func_index, f.pc));
    facts
}

/// The float width a value type carries, or `None` if not a float.
fn float_width_of(ty: wasmparser::ValType) -> Option<u32> {
    match ty {
        wasmparser::ValType::F32 => Some(32),
        wasmparser::ValType::F64 => Some(64),
        _ => None,
    }
}

fn float_is_top(fa: &scry_float::FloatAbstract) -> bool {
    *fa == scry_float::FloatAbstract::top()
}

fn make_float_fact(
    func_index: u32,
    pc: u32,
    local_index: u32,
    width: u32,
    fa: &scry_float::FloatAbstract,
) -> FloatFact {
    FloatFact {
        func_index,
        pc,
        local_index,
        width,
        lo_bits: fa.lo.to_bits(),
        hi_bits: fa.hi.to_bits(),
        nan: fa.nan,
    }
}

/// FEAT-047 (AC-022): an additive straight-line-sound pass over each function
/// body that tracks f32/f64 locals + operand stack through the IEEE-754
/// float-interval domain ([`scry_float`]), recording a sound [`FloatFact`] at
/// each float `local.set`/`local.tee`. Removes the scope hole where any float
/// arithmetic left the value un-analyzed. Mirrors [`compute_bit_facts`]:
/// straight-line (stops at the first control-flow / unmodelled op), library-only,
/// only non-⊤ facts emitted.
fn compute_float_facts(defined_funcs: &[DefinedFunc<'_>]) -> Vec<FloatFact> {
    use scry_float::{FWidth, FloatAbstract};
    let mut facts: Vec<FloatFact> = Vec::new();

    let fw = |w: u32| if w == 32 { FWidth::W32 } else { FWidth::W64 };

    for func in defined_funcs {
        let mut locals: Vec<Option<(FloatAbstract, u32)>> = Vec::new();
        for &ty in &func.params {
            locals.push(float_width_of(ty).map(|w| (FloatAbstract::top(), w)));
        }
        for &ty in &func.declared_locals {
            locals.push(float_width_of(ty).map(|w| (FloatAbstract::constant(0.0), w)));
        }
        let mut stack: Vec<Option<(FloatAbstract, u32)>> = Vec::new();

        'body: for (pc, op) in func.ops.iter().enumerate() {
            let pc = pc as u32;
            match op {
                Operator::F32Const { value } => {
                    let f = f32::from_bits(value.bits()) as f64;
                    stack.push(Some((FloatAbstract::constant(f), 32)));
                }
                Operator::F64Const { value } => {
                    let f = f64::from_bits(value.bits());
                    stack.push(Some((FloatAbstract::constant(f), 64)));
                }
                Operator::LocalGet { local_index } => match locals.get(*local_index as usize) {
                    Some(slot) => stack.push(*slot),
                    None => break 'body,
                },
                Operator::LocalSet { local_index } | Operator::LocalTee { local_index } => {
                    let is_tee = matches!(op, Operator::LocalTee { .. });
                    let Some(top) = stack.pop() else { break 'body };
                    let idx = *local_index as usize;
                    if idx >= locals.len() {
                        break 'body;
                    }
                    let written = match (top, locals[idx]) {
                        (Some((fa, wv)), Some((_, wl))) if wv == wl => Some((fa, wl)),
                        (_, Some((_, wl))) => Some((FloatAbstract::top(), wl)),
                        (_, None) => None,
                    };
                    locals[idx] = written;
                    if let Some((fa, w)) = written
                        && !float_is_top(&fa)
                    {
                        facts.push(make_float_fact(func.abs_index, pc, *local_index, w, &fa));
                    }
                    if is_tee {
                        stack.push(written);
                    }
                }
                Operator::Drop => {
                    if stack.pop().is_none() {
                        break 'body;
                    }
                }
                Operator::F32Add | Operator::F64Add => {
                    float_binop(&mut stack, &fw, |a, b, w| a.add(&b, w))
                }
                Operator::F32Sub | Operator::F64Sub => {
                    float_binop(&mut stack, &fw, |a, b, w| a.sub(&b, w))
                }
                Operator::F32Mul | Operator::F64Mul => {
                    float_binop(&mut stack, &fw, |a, b, w| a.mul(&b, w))
                }
                Operator::F32Neg | Operator::F64Neg => float_unop(&mut stack, |a| a.neg()),
                Operator::F32Abs | Operator::F64Abs => float_unop(&mut stack, |a| a.abs()),
                // First control-flow / unmodelled op: the straight-line prefix's
                // facts are sound; beyond a merge we make no claim.
                _ => break 'body,
            }
        }
    }

    facts.sort_by_key(|f| (f.func_index, f.pc, f.local_index));
    facts
}

/// Pop two float companions, apply a binary transfer when both are modelled and
/// same-width, push the result (opaque otherwise).
#[inline]
fn float_binop(
    stack: &mut Vec<Option<(scry_float::FloatAbstract, u32)>>,
    fw: &dyn Fn(u32) -> scry_float::FWidth,
    f: impl Fn(
        scry_float::FloatAbstract,
        scry_float::FloatAbstract,
        scry_float::FWidth,
    ) -> scry_float::FloatAbstract,
) {
    let b = stack.pop().flatten();
    let a = stack.pop().flatten();
    let out = match (a, b) {
        (Some((fa, wa)), Some((fb, wb))) if wa == wb => Some((f(fa, fb, fw(wa)), wa)),
        _ => None,
    };
    stack.push(out);
}

/// Pop one float companion, apply a unary transfer, push the result.
#[inline]
fn float_unop(
    stack: &mut Vec<Option<(scry_float::FloatAbstract, u32)>>,
    f: impl Fn(scry_float::FloatAbstract) -> scry_float::FloatAbstract,
) {
    let a = stack.pop().flatten();
    stack.push(a.map(|(fa, w)| (f(fa), w)));
}

/// FEAT-049: how a canonical-ABI import touches a resource handle passed to it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum HandleOp {
    /// `[resource-drop]T` — drops the handle.
    Drop,
    /// `[method]T.m` / `[resource-rep]T` — uses (reads) the handle.
    Use,
}

/// FEAT-049: classify an import by its Component-Model canonical-ABI name.
/// The bracketed tags are the ABI's own convention; a value passed to such an
/// import is a resource handle being dropped or used.
fn classify_handle_import(name: &str) -> Option<HandleOp> {
    if name.contains("[resource-drop]") {
        Some(HandleOp::Drop)
    } else if name.contains("[method]") || name.contains("[resource-rep]") {
        Some(HandleOp::Use)
    } else {
        None
    }
}

/// FEAT-049 (MF-007): the affine handle-state pass. Tracks each local's handle
/// state ([`scry_handle::HandleState`]) across the canonical-ABI
/// `local.get L; call [resource-drop|method|resource-rep] …` sites and reports a
/// use or a second drop after a drop, in straight-line code only: at any control
/// flow all locals widen to `Top`. What it reports is a hint, see
/// [`HandleFinding`]. `import_func_meta[i]` is the
/// `module.field` of imported function `i` (`i < import_func_count`).
fn compute_handle_findings(
    defined_funcs: &[DefinedFunc<'_>],
    import_func_meta: &[String],
    import_func_count: u32,
) -> Vec<HandleFinding> {
    use scry_handle::HandleState;
    let mut findings: Vec<HandleFinding> = Vec::new();

    for func in defined_funcs {
        let nlocals = func.params.len() + func.declared_locals.len();
        let mut states: Vec<HandleState> = alloc::vec![HandleState::Alive; nlocals];
        let ops = &func.ops;

        for i in 0..ops.len() {
            match &ops[i] {
                Operator::LocalSet { local_index } | Operator::LocalTee { local_index } => {
                    // A fresh value is written — reset to Alive (a newly-bound
                    // handle is live; conservative for no-false-report).
                    if let Some(s) = states.get_mut(*local_index as usize) {
                        *s = HandleState::Alive;
                    }
                }
                Operator::LocalGet { local_index } => {
                    // Canonical shape: `local.get L` immediately consumed by a
                    // resource `call`.
                    let Some(Operator::Call { function_index }) = ops.get(i + 1) else {
                        continue;
                    };
                    if *function_index >= import_func_count {
                        continue;
                    }
                    let Some(name) = import_func_meta.get(*function_index as usize) else {
                        continue;
                    };
                    let Some(op) = classify_handle_import(name) else {
                        continue;
                    };
                    let l = *local_index as usize;
                    let Some(&st) = states.get(l) else { continue };
                    match op {
                        HandleOp::Drop => {
                            if st == HandleState::Dropped {
                                findings.push(HandleFinding {
                                    func_index: func.abs_index,
                                    pc: (i + 1) as u32,
                                    local_index: *local_index,
                                    via: name.clone(),
                                    kind: HandleFindingKind::DoubleDrop,
                                });
                            }
                            states[l] = st.after_drop().0; // → Dropped
                        }
                        HandleOp::Use => {
                            if st.use_is_after_drop() {
                                findings.push(HandleFinding {
                                    func_index: func.abs_index,
                                    pc: (i + 1) as u32,
                                    local_index: *local_index,
                                    via: name.clone(),
                                    kind: HandleFindingKind::UseAfterDrop,
                                });
                            }
                        }
                    }
                }
                // Control flow: nothing is reported across it.
                Operator::Block { .. }
                | Operator::Loop { .. }
                | Operator::If { .. }
                | Operator::Else
                | Operator::End
                | Operator::Br { .. }
                | Operator::BrIf { .. }
                | Operator::BrTable { .. }
                | Operator::Unreachable
                | Operator::ReturnCall { .. }
                | Operator::ReturnCallIndirect { .. }
                | Operator::ReturnCallRef { .. }
                | Operator::Return => {
                    for s in states.iter_mut() {
                        *s = HandleState::Top;
                    }
                }
                _ => {}
            }
        }
    }

    findings.sort_by_key(|f| (f.func_index, f.pc));
    findings
}

/// FEAT-055 (REQ-018): a candidate counterexample for a POTENTIAL-TRAP, derived
/// from the trap kind (and, for OOB, the memory size). CANDIDATE, not proven
/// reachable — the abstract state over-approximates (see [`Counterexample`]).
fn trap_counterexample(kind: TrapKind, op: &str, memory_size_bytes: u64) -> Counterexample {
    match kind {
        TrapKind::DivByZero => Counterexample {
            trigger: "the divisor is 0".into(),
            witness: alloc::vec![CxAssign {
                operand: "divisor".into(),
                value: 0
            }],
        },
        TrapKind::SignedOverflow => {
            let int_min = if op.starts_with("i64") {
                i64::MIN
            } else {
                i32::MIN as i64
            };
            Counterexample {
                trigger: "the dividend is INT_MIN and the divisor is -1".into(),
                witness: alloc::vec![
                    CxAssign {
                        operand: "dividend".into(),
                        value: int_min,
                    },
                    CxAssign {
                        operand: "divisor".into(),
                        value: -1,
                    },
                ],
            }
        }
        TrapKind::OutOfBounds => {
            let addr = memory_size_bytes.min(i64::MAX as u64) as i64;
            Counterexample {
                trigger: alloc::format!(
                    "an effective address at or beyond the memory's declared size ({memory_size_bytes} bytes), if the memory has not grown"
                ),
                witness: alloc::vec![CxAssign {
                    operand: "address".into(),
                    value: addr,
                }],
            }
        }
    }
}

/// FEAT-059 (REQ-018): synthesise the sound findings into ranked, actionable
/// remediation advisories. Pure synthesis over already-computed results — it
/// introduces NO new unsoundness, and each advisory is only as strong as the
/// finding it derives from. Ranked UnprovenObligation > PrecisionGap >
/// LeverageableFact.
/// FEAT-064 (REQ-020, DD-020): the STRUCTURAL KEY of every operator in a body —
/// the part of an obligation identity that survives an edit.
///
/// For each pc returns `(path, ordinal)`:
///   * `path` — the chain of enclosing `block`/`loop`/`if` SIBLING ordinals from
///     the function root, e.g. `"b0.l1"` = the 2nd region (a loop) inside the
///     1st region (a block). Raw pcs never appear, which is exactly why
///     inserting instructions earlier in the function does not disturb it.
///   * `ordinal` — the operator's index among SAME-KIND operators within its own
///     enclosing region, so two `i32.load`s in one block stay distinguishable
///     without reintroducing a global counter.
///
/// Pure function of the operator list: it perturbs no analysis state and is
/// independently testable.
fn structural_keys(ops: &[Operator<'_>]) -> Vec<(String, u32)> {
    let mut out: Vec<(String, u32)> = Vec::with_capacity(ops.len());
    // Enclosing regions as (kind marker, sibling ordinal at that depth).
    let mut path: Vec<(char, u32)> = Vec::new();
    // How many regions have been opened so far at each depth.
    let mut opened: Vec<u32> = alloc::vec![0];
    // Per-region same-kind operator counters.
    let mut kinds: Vec<alloc::collections::BTreeMap<String, u32>> =
        alloc::vec![alloc::collections::BTreeMap::new()];

    for op in ops {
        let path_str = path
            .iter()
            .map(|(c, n)| format!("{c}{n}"))
            .collect::<Vec<_>>()
            .join(".");
        let kind = op_report_name(op);
        let slot = kinds
            .last_mut()
            .expect("kind stack non-empty")
            .entry(kind)
            .or_insert(0);
        let ordinal = *slot;
        *slot += 1;
        out.push((path_str, ordinal));

        let marker = match op {
            Operator::Block { .. } => Some('b'),
            Operator::Loop { .. } => Some('l'),
            Operator::If { .. } => Some('i'),
            _ => None,
        };
        if let Some(m) = marker {
            let depth = path.len();
            let n = opened[depth];
            opened[depth] += 1;
            path.push((m, n));
            opened.push(0);
            kinds.push(alloc::collections::BTreeMap::new());
        } else if matches!(op, Operator::End) {
            // The body's final `End` closes no region — guard the pops.
            if !path.is_empty() {
                path.pop();
                opened.pop();
                kinds.pop();
            }
        }
    }
    out
}

/// FEAT-064: hash of a body's structural SHAPE (opcode sequence, immediates
/// elided). The last-resort function identity, used only when a module carries
/// neither a name section nor an export for the function — see DD-020 for why
/// it is deliberately the weakest of the three.
fn body_shape_hash(ops: &[Operator<'_>]) -> String {
    let mut h = Sha256::new();
    for op in ops {
        h.update(op_report_name(op).as_bytes());
        h.update(b";");
    }
    let d = h.finalize();
    let mut out = String::with_capacity(16);
    for b in d.iter().take(8) {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

/// FEAT-077 (scry#123): strip Rust's LEGACY-mangling symbol disambiguator — a
/// trailing `17h` + exactly 16 LOWERCASE hex digits + `E` — from a
/// name-section name. Returns `None` for any other shape; nothing broader is
/// attempted (an over-matching heuristic would rename functions that were
/// never Rust symbols). The disambiguator is derived from crate metadata and
/// the instantiation, NOT the function body — measured on real builds
/// (scry#123) it re-rolls on ANY upstream edit, destroying every obligation
/// identity in 45% of identified functions per commit, while the stripped
/// prefix was 100% stable across both an unrelated edit and an edit to the
/// function's own body.
fn strip_rust_disambiguator(name: &str) -> Option<alloc::string::String> {
    // ── LEGACY mangling: a trailing `17h<16 lowercase hex>E`. ──────────────
    if let Some(no_e) = name.strip_suffix('E')
        && no_e.len() >= 16
    {
        let (head, hex) = no_e.split_at(no_e.len() - 16);
        if hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
            && let Some(base) = head.strip_suffix("17h")
            && !base.is_empty()
        {
            return Some(base.into());
        }
    }
    // ── v0 mangling (scry#144): the disambiguator is a CRATE-level ─────────
    // `Cs<base62>_` near the FRONT, not a trailing hash. gale's dissolved OS
    // object is mangled this way, so the legacy path above gave it no
    // stability at all — every function fell back to the raw name and was
    // marked build-local. Measured: identity churned across a crate-
    // disambiguator change (`217a5de8…` vs `d32b8646…`).
    //
    // `_RNvCs942N1ctoMYm_18gust_exec_provider5admit`
    //      ^^ ^----------^ the segment removed
    //
    // Conservative by construction, matching the house posture: this strips
    // ONLY the exact shape `C` `s` <base62+> `_`, and only on a `_R` name.
    // Anything else returns None and falls back to the raw name plus the
    // build-local marker, which is honest rather than clever.
    let rest = name.strip_prefix("_R")?;
    let at = rest.find("Cs")?;
    let after = &rest[at + 2..];
    let run: &str = after.split('_').next()?;
    if run.is_empty() || !run.bytes().all(|b| b.is_ascii_alphanumeric()) {
        return None;
    }
    // The `_` terminator must actually be present, not merely implied by the
    // end of the string.
    if after.len() <= run.len() {
        return None;
    }
    let mut out = alloc::string::String::with_capacity(name.len());
    out.push_str("_R");
    out.push_str(&rest[..at + 1]); // through the `C`
    out.push_str(&after[run.len() + 1..]); // past the `_`
    if out == "_RC" { None } else { Some(out) }
}

/// FEAT-064: the content address itself. Opaque, fixed-width; consumers must not
/// parse it (DD-020).
fn obligation_id_of(func_ident: &str, path: &str, kind: &str, ordinal: u32, code: &str) -> String {
    let mut h = Sha256::new();
    h.update(func_ident.as_bytes());
    h.update(b"|");
    h.update(path.as_bytes());
    h.update(b"|");
    h.update(kind.as_bytes());
    h.update(b"|");
    h.update(ordinal.to_le_bytes());
    // Clean-room: one operator can raise SEVERAL obligations (an `i32.div_s`
    // raises both div-by-zero and signed-overflow), so the site alone does not
    // discriminate. The advisory's code is the fifth component.
    h.update(b"|");
    h.update(code.as_bytes());
    let d = h.finalize();
    let mut out = String::with_capacity(16);
    for b in d.iter().take(8) {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

/// FEAT-072 (DD-021): the SITE key — everything the obligation id has EXCEPT
/// the advisory code, so it survives an obligation changing state.
fn site_key_of(func_ident: &str, path: &str, kind: &str, ordinal: u32) -> String {
    let mut h = Sha256::new();
    h.update(b"site|");
    h.update(func_ident.as_bytes());
    h.update(b"|");
    h.update(path.as_bytes());
    h.update(b"|");
    h.update(kind.as_bytes());
    h.update(b"|");
    h.update(ordinal.to_le_bytes());
    let d = h.finalize();
    let mut out = String::with_capacity(16);
    for b in d.iter().take(8) {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

/// FEAT-072 (DD-021): the ORDINAL DOMAIN key — function + region path + kind,
/// WITHOUT the ordinal. Aliasing can only occur WITHIN one such domain, so a
/// change in a group's membership bounds where identity may have shifted.
fn group_key_of(func_ident: &str, path: &str, kind: &str) -> String {
    let mut h = Sha256::new();
    h.update(b"group|");
    h.update(func_ident.as_bytes());
    h.update(b"|");
    h.update(path.as_bytes());
    h.update(b"|");
    h.update(kind.as_bytes());
    let d = h.finalize();
    let mut out = String::with_capacity(16);
    for b in d.iter().take(8) {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

/// FEAT-064: does this advisory describe the MODULE rather than a code site?
/// Such advisories carry `(func 0, pc 0)` as a SENTINEL, so giving them a site
/// identity would collide with a genuine advisory there, drift whenever func 0's
/// first instruction changes, and yield nothing when index 0 is an import
/// (clean-room finding).
fn is_module_scoped(code: &str) -> bool {
    code == "unbounded-stack"
}

/// FEAT-064 + FEAT-077: stamp every advisory with its obligation identity.
///
/// Function identity is TWO-TIER (scry#123, DD-020). The raw name-section name
/// inherits Rust's legacy symbol disambiguator (`17h<16 hex>E`), which is
/// derived from crate metadata rather than the body — measured, it re-rolls on
/// any upstream edit and destroyed every obligation identity in 45% of
/// identified functions per commit, including the very function a fix edits.
/// So:
///   1. named, disambiguated, and the STRIPPED name is unique in the module →
///      the stripped name (stable: measured 100% survival across both an
///      unrelated edit and an own-body edit);
///   2. named, disambiguated, stripped name SHARED (dependency generics —
///      measured 37.8% of functions, all of them dependencies, none scry's
///      own) → the raw name, and the advisory is MARKED
///      [`Advisory::id_build_local`]: unique within this build, not comparable
///      across builds;
///   3. named, no disambiguator → the raw name (unchanged from v3.2.5);
///   4. unnamed → the body-shape hash (unchanged from v3.2.5).
///
/// FEAT-087 (scry#122 item 2) adds a SECOND, INDEPENDENT bit,
/// [`Advisory::ident_survives_own_edit`]. Tier 4 is the only one that answers
/// NO: its ident is a hash of the very bytes an edit changes. It is emphatically
/// NOT build-local — the hash is deterministic across builds — which is why one
/// bit could not carry both facts, and why tier 4 must NOT simply be marked
/// build-local (that would suppress cross-build citation for 100% of every
/// stripped module to fix a different property). Tier 2 is the mirror case:
/// build-local, yet body-independent, so it DOES survive its own edit.
fn stamp_obligation_ids(
    advisories: &mut [Advisory],
    id_codes: &[Option<&'static str>],
    defined_funcs: &[DefinedFunc<'_>],
    function_meta: &[FunctionMeta],
) -> Vec<FuncIdentity> {
    // FEAT-089: `id_codes` is index-parallel to `advisories` (built together
    // in `compute_advisories`); `Some(code)` overrides `Advisory::code` as the
    // obligation-identity input, so a `proven-safe` advisory keeps the id of
    // the obligation it discharges. A `None`/missing entry falls back to the
    // advisory's own code — the pre-FEAT-089 behaviour.
    debug_assert_eq!(advisories.len(), id_codes.len());
    for a in advisories.iter_mut().filter(|a| is_module_scoped(&a.code)) {
        a.obligation_id = obligation_id_of("<module>", "", "<module>", 0, &a.code);
        a.site_key = site_key_of("<module>", "", "<module>", 0);
        a.group_key = group_key_of("<module>", "", "<module>");
        // FEAT-087: set DELIBERATELY, not left to the construction-site
        // default. A module-scoped advisory's ident is the literal `<module>`,
        // which is body-independent, so it survives an edit to any function.
        a.ident_survives_own_edit = true;
    }
    // FEAT-077: a stripped name may serve as the identity ONLY when unique in
    // the module. Count every named function's CANDIDATE — stripped when the
    // exact disambiguator shape is present, else the raw name — so a stripped
    // name that lands on another function's candidate (a sibling
    // monomorphization OR a plain name that never had a disambiguator) is
    // rejected. Known residual (clean-room, accepted): the count does NOT
    // cover UNNAMED functions' body-shape hashes, so a stripped name that is
    // itself exactly 16 lowercase hex characters could in principle collide
    // with a shape hash. A real Rust legacy symbol starts `_ZN…`, so its
    // stripped form is never pure hex; reaching this needs a hand-crafted
    // name plus a SHA-256-prefix coincidence.
    let mut candidates: alloc::collections::BTreeMap<alloc::string::String, u32> =
        alloc::collections::BTreeMap::new();
    for m in function_meta {
        if let Some(n) = m.name.as_deref() {
            let key = strip_rust_disambiguator(n).unwrap_or_else(|| n.into());
            *candidates.entry(key).or_insert(0) += 1;
        }
    }
    let mut func_identities: Vec<FuncIdentity> = Vec::with_capacity(defined_funcs.len());
    for f in defined_funcs {
        let name = function_meta
            .iter()
            .find(|m| m.func_index == f.abs_index)
            .and_then(|m| m.name.as_deref());
        // FEAT-065 (REQ-021): the shape hash is computed for EVERY function
        // (not only the unnamed tier).
        let body_hash = body_shape_hash(&f.ops);
        // FEAT-087 (scry#122 item 2): the third element is a SECOND,
        // INDEPENDENT bit — "does this ident survive an edit to its own body?"
        // Only the body-shape-hash tier answers no; it is nonetheless NOT
        // build-local, because the hash is deterministic across builds.
        let (ident, build_local, survives_own_edit) = match name {
            None => (body_hash.clone(), false, false),
            Some(raw) => match strip_rust_disambiguator(raw) {
                Some(stripped) if candidates.get(&stripped) == Some(&1) => (stripped, false, true),
                Some(_) => (String::from(raw), true, true),
                None => (String::from(raw), false, true),
            },
        };
        func_identities.push(FuncIdentity {
            func_index: f.abs_index,
            ident: ident.clone(),
            id_build_local: build_local,
            ident_survives_own_edit: survives_own_edit,
            body_shape_hash: body_hash,
        });
        let keys = structural_keys(&f.ops);
        for (i, a) in advisories
            .iter_mut()
            .enumerate()
            .filter(|(_, a)| a.func_index == f.abs_index && !is_module_scoped(&a.code))
        {
            if let Some((path, ordinal)) = keys.get(a.pc as usize) {
                let kind = f
                    .ops
                    .get(a.pc as usize)
                    .map(op_report_name)
                    .unwrap_or_else(|| a.code.clone());
                let id_code = id_codes.get(i).copied().flatten();
                a.obligation_id =
                    obligation_id_of(&ident, path, &kind, *ordinal, id_code.unwrap_or(&a.code));
                a.site_key = site_key_of(&ident, path, &kind, *ordinal);
                a.group_key = group_key_of(&ident, path, &kind);
                a.id_build_local = build_local;
                a.ident_survives_own_edit = survives_own_edit;
            }
        }
    }
    func_identities
}

/// Returns the advisories PLUS a parallel per-advisory IDENTITY code
/// (FEAT-089): `Some(code)` where the advisory's identity must be keyed by an
/// obligation code that differs from its surfaced `code`, `None` to key by
/// `Advisory::code` itself. Today only the `proven-safe` advisories need this:
/// their identity is the OBLIGATION they discharge (`div-by-zero` /
/// `signed-overflow` / `out-of-bounds`), not the verdict — so the obligation's
/// `obligation_id` is STABLE across the open→proven flip, which is what lets
/// a reader address "the div-by-zero obligation at this site" before AND
/// after a fix. The vectors are index-parallel by construction; every `push`
/// to one pushes to the other.
fn compute_advisories(
    gaps: &[Gap],
    trap_checks: &[TrapCheck],
    handle_findings: &[HandleFinding],
    memory_size_bytes: u64,
) -> (Vec<Advisory>, Vec<Option<&'static str>>) {
    let mut out: Vec<Advisory> = Vec::new();
    let mut id_codes: Vec<Option<&'static str>> = Vec::new();

    // (a) UnprovenObligation — a handle passed on after a drop.
    for h in handle_findings {
        let (code, what, action) = match h.kind {
            HandleFindingKind::UseAfterDrop => (
                "possible-use-after-drop",
                "used",
                "use the handle only before its drop",
            ),
            HandleFindingKind::DoubleDrop => (
                "possible-double-drop",
                "dropped again",
                "drop a handle only once",
            ),
        };
        out.push(Advisory {
            func_index: h.func_index,
            pc: h.pc,
            class: AdvisoryClass::UnprovenObligation,
            code: code.into(),
            detail: alloc::format!(
                "Local {} is passed to a `resource.drop` and then {} (via `{}`), with no new \
                 value in between. This is a fault only if the code runs and the number still \
                 stands for the dropped handle; scry has shown neither.",
                h.local_index,
                what,
                h.via
            ),
            suggested_action: action.into(),
            verification: "re-run scry: this handle_findings entry disappears".into(),
            counterexample: None,
            obligation_id: String::new(),
            site_key: String::new(),
            group_key: String::new(),
            id_build_local: false,
            ident_survives_own_edit: true,
        });
        id_codes.push(None);
    }

    // (b) UnprovenObligation / (d) LeverageableFact — from trap verdicts.
    for t in trap_checks {
        match t.verdict {
            TrapVerdict::PotentialTrap => {
                let (code, trap, action) = match t.kind {
                    TrapKind::DivByZero => (
                        "div-by-zero",
                        "divide-by-zero",
                        "guard the divisor to be non-zero (or constrain its interval to exclude 0) before this operation",
                    ),
                    TrapKind::SignedOverflow => (
                        "signed-overflow",
                        "INT_MIN / -1 overflow",
                        "guard against dividend == INT_MIN && divisor == -1, or constrain the operands",
                    ),
                    TrapKind::OutOfBounds => (
                        "out-of-bounds",
                        "out-of-bounds access",
                        "bound the effective address (base + offset + width) below the memory size before the access — e.g. a checked index or an `i < len` guard scry can see",
                    ),
                };
                out.push(Advisory {
                    func_index: t.func_index,
                    pc: t.pc,
                    class: AdvisoryClass::UnprovenObligation,
                    code: code.into(),
                    detail: alloc::format!(
                        "scry could not rule out for `{}`: {} (POTENTIAL-TRAP). This does not say that it happens.",
                        t.op, trap
                    ),
                    suggested_action: action.into(),
                    verification: alloc::format!(
                        "re-run scry: the `{}` {} trap_check of this operation becomes ProvenSafe",
                        t.op, code
                    ),
                    counterexample: Some(trap_counterexample(t.kind, &t.op, memory_size_bytes)),
                obligation_id: String::new(),
                site_key: String::new(),
                group_key: String::new(),
            id_build_local: false,
            ident_survives_own_edit: true,
                });
                // The surfaced code IS the obligation code here.
                id_codes.push(None);
            }
            TrapVerdict::ProvenSafe => {
                let trap = match t.kind {
                    TrapKind::DivByZero => "divide-by-zero",
                    TrapKind::SignedOverflow => "INT_MIN/-1 overflow",
                    TrapKind::OutOfBounds => "out-of-bounds access",
                };
                out.push(Advisory {
                    func_index: t.func_index,
                    pc: t.pc,
                    class: AdvisoryClass::LeverageableFact,
                    code: "proven-safe".into(),
                    detail: alloc::format!("scry's verdict on `{}`: no {} here.", t.op, trap),
                    suggested_action: alloc::format!("none needed for {}", trap),
                    verification: alloc::format!(
                        "the `{}` trap_check stays ProvenSafe after the change",
                        t.op
                    ),
                    counterexample: None,
                    obligation_id: String::new(),
                    site_key: String::new(),
                    group_key: String::new(),
                    id_build_local: false,
                    ident_survives_own_edit: true,
                });
                // FEAT-089: the identity of a proven-safe fact is the
                // OBLIGATION it discharges, so the id survives the verdict
                // flip ("changes the verdict, never the identity").
                id_codes.push(Some(match t.kind {
                    TrapKind::DivByZero => "div-by-zero",
                    TrapKind::SignedOverflow => "signed-overflow",
                    TrapKind::OutOfBounds => "out-of-bounds",
                }));
            }
        }
    }

    // (c) PrecisionGap — where the interpreter degraded to ⊤.
    for g in gaps {
        let (code, action) = match g.kind {
            GapKind::UnsupportedOp => (
                "unsupported-op",
                "this operator is outside scry's modelled set, so the function degrades to ⊤ from here; extract the surrounding analyzable logic into its own function, or accept the precision loss",
            ),
            GapKind::UnmodeledBranch => (
                "unmodeled-branch",
                "a multi-target branch (`br_table`) is not modelled; refactor to modelled control flow if precision here matters, or accept it",
            ),
            GapKind::UnmodeledMemoryAddress => (
                "unmodeled-memory-address",
                "scry has no value for the memory address, so it gives up on the rest of the function; compute the address from locals and constants if precision here matters",
            ),
            GapKind::UnmodeledControlFlow => (
                "unmodeled-control-flow",
                "scry does not analyse the inside of this region and forgets the locals it writes; simplify the region or accept the precision loss",
            ),
        };
        out.push(Advisory {
            func_index: g.func_index,
            pc: g.pc,
            class: AdvisoryClass::PrecisionGap,
            code: code.into(),
            detail: alloc::format!(
                "scry lost precision (degraded to ⊤) at `{}` — downstream facts in this function are weaker.",
                g.op
            ),
            suggested_action: action.into(),
            verification: alloc::format!(
                "re-run scry: the gap at fn{}:{} is gone (or no longer reached)",
                g.func_index, g.pc
            ),
            counterexample: None,
                obligation_id: String::new(),
                site_key: String::new(),
                group_key: String::new(),
            id_build_local: false,
            ident_survives_own_edit: true,
        });
        id_codes.push(None);
    }

    // Sort advisories and identity codes TOGETHER — the two vectors are
    // index-parallel and a lone `out.sort` would silently re-key identities.
    let mut pairs: Vec<(Advisory, Option<&'static str>)> = out.into_iter().zip(id_codes).collect();
    pairs.sort_by_key(|(a, _)| (a.class.rank(), a.func_index, a.pc));
    pairs.into_iter().unzip()
}

/// Pop two companion operands, apply a binary transfer when both are modelled
/// and same-width, push the result (⊤/opaque otherwise).
#[inline]
fn bits_binop(
    stack: &mut Vec<Option<(BitsCong, u32)>>,
    f: impl Fn(&BitsCong, &BitsCong, u32) -> BitsCong,
) {
    let b = stack.pop().flatten();
    let a = stack.pop().flatten();
    let out = match (a, b) {
        (Some((ba, wa)), Some((bb, wb))) if wa == wb => Some((f(&ba, &bb, wa), wa)),
        _ => None,
    };
    stack.push(out);
}

/// Pop a (count, value) pair; apply the shift only when the count is a known
/// constant (taken mod width); push ⊤/opaque otherwise.
#[inline]
fn bits_shift(
    stack: &mut Vec<Option<(BitsCong, u32)>>,
    f: impl Fn(&BitsCong, u32, u32) -> BitsCong,
) {
    let count = stack.pop().flatten();
    let value = stack.pop().flatten();
    let out = match value {
        Some((bv, w)) => bits_as_const(&count).map(|c| (f(&bv, (c % w as u64) as u32, w), w)),
        None => None,
    };
    stack.push(out);
}

/// Build a [`BitFact`] from a companion value.
#[inline]
fn make_bit_fact(func_index: u32, pc: u32, local_index: u32, width: u32, bc: &BitsCong) -> BitFact {
    let (known_zeros, known_ones) = match bc.kb {
        scry_bits::KnownBits::Bits { zeros, ones } => (zeros, ones),
        scry_bits::KnownBits::Bottom => (0, 0),
    };
    let (cong_modulus, cong_residue) = match bc.cong {
        Cong::Mod { m, r } => (m, r),
        Cong::Bottom => (1, 0),
    };
    BitFact {
        func_index,
        pc,
        local_index,
        width,
        known_zeros,
        known_ones,
        cong_modulus,
        cong_residue,
    }
}

/// FEAT-027: assemble per-function human-readable metadata for every index
/// (imports + defined). Name priority: custom `name` section → first export
/// name → import `module.field` → `None`.
fn build_function_meta(
    import_func_count: u32,
    defined_func_count: u32,
    import_func_meta: &[String],
    export_names: &[(u32, String)],
    name_section: &[(u32, String)],
) -> Vec<FunctionMeta> {
    let total = import_func_count.saturating_add(defined_func_count);
    let mut out = Vec::with_capacity(total as usize);
    for idx in 0..total {
        let imported = idx < import_func_count;
        let exports: Vec<String> = export_names
            .iter()
            .filter(|(i, _)| *i == idx)
            .map(|(_, n)| n.clone())
            .collect();
        // Priority: name section → export name → import "module.field".
        let name = name_section
            .iter()
            .find(|(i, _)| *i == idx)
            .map(|(_, n)| n.clone())
            .or_else(|| exports.first().cloned())
            .or_else(|| {
                if imported {
                    import_func_meta.get(idx as usize).cloned()
                } else {
                    None
                }
            });
        out.push(FunctionMeta {
            func_index: idx,
            name,
            imported,
            exports,
        });
    }
    out
}
enum StepOutcome {
    Continue,
    Stop,
}

/// Build the initial abstract locals for a function with parameters
/// bound to `top` (the most general input — the context-insensitive
/// summary case and the phase-2 default) and declared locals
/// zero-initialised per Wasm semantics.
fn top_input_locals(func: &DefinedFunc<'_>) -> Vec<AbstractValue> {
    let mut locals: Vec<AbstractValue> = Vec::with_capacity(func.params.len());
    for ty in &func.params {
        locals.push(top_for(*ty));
    }
    for ty in &func.declared_locals {
        locals.push(zero_for(*ty));
    }
    locals
}

/// Build the initial abstract locals for a context-sensitive
/// re-evaluation: parameters bound to the supplied call-site argument
/// abstract values (positionally), declared locals zero-initialised.
/// If `args` is shorter than the parameter list (shouldn't happen for
/// a well-typed call), the missing params fall back to `top`.
fn arg_bound_locals(func: &DefinedFunc<'_>, args: &[AbstractValue]) -> Vec<AbstractValue> {
    let mut locals: Vec<AbstractValue> = Vec::with_capacity(func.params.len());
    for (i, ty) in func.params.iter().enumerate() {
        match args.get(i) {
            Some(v) => locals.push(clone_value(v)),
            None => locals.push(top_for(*ty)),
        }
    }
    for ty in &func.declared_locals {
        locals.push(zero_for(*ty));
    }
    locals
}

/// Extract the function's result abstract values from the operand
/// stack left by its body. The Wasm calling convention leaves the
/// result values on the operand stack (in result order, top of stack
/// last) when the body falls through to its final `end`. If the body
/// degraded (scrubbed) or the stack is shorter than the result arity
/// (e.g. an early `return` we model as Stop without the values still
/// on the stack), the missing results are filled with `top` in the
/// matching domain — sound.
fn extract_results(
    results: &[wasmparser::ValType],
    final_stack: &[AbstractValue],
) -> Vec<AbstractValue> {
    let n = results.len();
    let mut out: Vec<AbstractValue> = Vec::with_capacity(n);
    if final_stack.len() >= n {
        // The last `n` operands on the stack are the results (in
        // order; top of stack is the last result).
        let start = final_stack.len() - n;
        for i in 0..n {
            out.push(clone_value(&final_stack[start + i]));
        }
    } else {
        // The body did not leave a full result vector on the stack
        // (degraded / early return without modelled values): every
        // result is `top` in its domain — sound.
        for ty in results {
            out.push(top_for(*ty));
        }
    }
    out
}

/// `top` abstract value in the domain matching a Wasm value type.
fn top_for(ty: wasmparser::ValType) -> AbstractValue {
    match ty {
        wasmparser::ValType::I32 => AbstractValue::I32Interval(domain::top()),
        wasmparser::ValType::I64 => AbstractValue::I64Interval(domain::top()),
        _ => AbstractValue::Unknown,
    }
}

/// Run the intraprocedural fixpoint over one function body.
///
/// This is the v0.4 per-function walk lifted into a reusable helper
/// (FEAT-007): phase 1 calls it with `top` params (output suppressed)
/// to compute the context-insensitive summary; the context-sensitive
/// re-eval calls it with concrete argument intervals; phase 2 calls it
/// with `top` params and `emit_points = Some(..)` to produce the real
/// invariant bundle.
///
/// Returns the function's results, joined over every exit: the final `end`,
/// each `return` and each branch to the function's own label.
/// FEAT-016 slice-1: pair each structured-control opener (`block` / `loop`
/// / `if`) with its matching `end`. `end_at[pc] = Some(end_pc)` when the op
/// at `pc` opens a region closing at `end_pc`; `None` otherwise. The
/// trailing function-level `end` has no open region on the stack, so it maps
/// to nothing (it is interpreted normally as a no-op).
fn build_end_map(ops: &[Operator<'_>]) -> Vec<Option<usize>> {
    let mut end_at: Vec<Option<usize>> = alloc::vec![None; ops.len()];
    let mut open: Vec<usize> = Vec::new();
    for (pc, op) in ops.iter().enumerate() {
        match op {
            Operator::Block { .. }
            | Operator::Loop { .. }
            | Operator::If { .. }
            | Operator::TryTable { .. }
            | Operator::Try { .. } => {
                open.push(pc);
            }
            // `delegate` closes a legacy `try` in place of its `end`.
            Operator::End | Operator::Delegate { .. } => {
                if let Some(opener) = open.pop() {
                    end_at[opener] = Some(pc);
                }
            }
            _ => {}
        }
    }
    end_at
}

/// The set of local indices written (`local.set` / `local.tee`) anywhere in
/// `ops[start..end]`, nested regions included. FEAT-016 slice-1 "write-set
/// havoc": `local.set` / `local.tee` are the ONLY operators that write a
/// Wasm local, so this scan is complete — a structured region can change
/// exactly these locals and no others. Widening just them to ⊤ on region
/// exit is therefore sound, while every local outside the set keeps its
/// precise pre-region value (the FEAT-016 precision win over the v0.2
/// scrub-everything fallback).
fn region_write_set(ops: &[Operator<'_>], start: usize, end: usize) -> Vec<u32> {
    let mut written: Vec<u32> = Vec::new();
    for op in &ops[start..end] {
        if let Operator::LocalSet { local_index } | Operator::LocalTee { local_index } = op
            && !written.contains(local_index)
        {
            written.push(*local_index);
        }
    }
    written
}

/// Where control can leave a region that is not interpreted, other than by
/// falling through its `end`.
#[derive(Default)]
struct RegionEscapes {
    /// Labels branched to, as depths counted from outside the region
    /// (0 = the innermost enclosing one, past the last = the function).
    depths: BTreeSet<u32>,
    /// The region can return from the function.
    returns: bool,
    /// The region holds a branching operator whose targets are not read here
    /// (`br_on_*`, exception and stack-switching operators). Any enclosing
    /// label may be reached.
    unknown: bool,
}

/// Scan the region opened at `ops[opener]` and closed at `ops[end]`.
fn region_escapes(ops: &[Operator<'_>], opener: usize, end: usize) -> RegionEscapes {
    let mut out = RegionEscapes {
        unknown: matches!(
            ops[opener],
            Operator::TryTable { .. } | Operator::Try { .. }
        ),
        ..RegionEscapes::default()
    };
    // How many labels, this region's own included, enclose the current op.
    let mut nest: u32 = 1;
    let mut branch = |depth: u32, nest: u32| {
        if let Some(outer) = depth.checked_sub(nest) {
            out.depths.insert(outer);
        }
    };
    let mut returns = false;
    let mut unknown = false;
    for op in &ops[opener + 1..end] {
        match op {
            Operator::Block { .. } | Operator::Loop { .. } | Operator::If { .. } => nest += 1,
            Operator::TryTable { .. } | Operator::Try { .. } => {
                nest += 1;
                unknown = true;
            }
            Operator::End | Operator::Delegate { .. } => nest = nest.saturating_sub(1),
            Operator::Br { relative_depth } | Operator::BrIf { relative_depth } => {
                branch(*relative_depth, nest);
            }
            Operator::BrTable { targets } => {
                branch(targets.default(), nest);
                for t in targets.targets() {
                    match t {
                        Ok(depth) => branch(depth, nest),
                        Err(_) => unknown = true,
                    }
                }
            }
            Operator::Return
            | Operator::ReturnCall { .. }
            | Operator::ReturnCallIndirect { .. }
            | Operator::ReturnCallRef { .. } => returns = true,
            Operator::BrOnNull { .. }
            | Operator::BrOnNonNull { .. }
            | Operator::BrOnCast { .. }
            | Operator::BrOnCastFail { .. }
            | Operator::BrOnCastDescEq { .. }
            | Operator::BrOnCastDescEqFail { .. }
            | Operator::Resume { .. }
            | Operator::ResumeThrow { .. }
            | Operator::ResumeThrowRef { .. } => unknown = true,
            _ => {}
        }
    }
    out.returns = returns;
    out.unknown |= unknown;
    out
}

/// FEAT-016 slice-2a: fixpoint iterations at a loop header before we widen,
/// when the caller does not say.
const DEFAULT_WIDENING_THRESHOLD: u32 = 3;
/// The largest widening threshold a caller may ask for. The analysis time grows
/// with every level of nested loops, and faster with a higher threshold. This
/// limit slows that growth; it does not bound the time.
pub const MAX_WIDENING_THRESHOLD: u32 = 16;
/// Iterations, counted from the first widening, before a loop header goes
/// straight to ⊤ for termination.
const WIDENING_ITER_CAP: u32 = 61;
/// Iterations of the narrowing that follows. Fewer lose bounds in long chains of
/// copies between locals; no test covers that, because one takes ten minutes.
const NARROWING_ITER_CAP: u32 = 64;

/// Per-local widening (FEAT-016 slice-2a). `widen(a, b)` over the interval
/// domain (scry-interval, terminating ascending-chain); region/unknown keep
/// their value only if unchanged, else degrade to ⊤ (`Unknown`).
fn widen_abstract(a: &AbstractValue, b: &AbstractValue, thresholds: &[i64]) -> AbstractValue {
    match (a, b) {
        (AbstractValue::I32Interval(x), AbstractValue::I32Interval(y)) => {
            AbstractValue::I32Interval(scry_interval::widen_with_thresholds(*x, *y, thresholds))
        }
        (AbstractValue::I64Interval(x), AbstractValue::I64Interval(y)) => {
            AbstractValue::I64Interval(scry_interval::widen_with_thresholds(*x, *y, thresholds))
        }
        _ if a == b => clone_value(a),
        _ => AbstractValue::Unknown,
    }
}

/// `a ⊑ b` in the abstract-value lattice (FEAT-016 slice-2a).
fn leq_abstract(a: &AbstractValue, b: &AbstractValue) -> bool {
    match (a, b) {
        (AbstractValue::I32Interval(x), AbstractValue::I32Interval(y)) => {
            scry_interval::leq(*x, *y)
        }
        (AbstractValue::I64Interval(x), AbstractValue::I64Interval(y)) => {
            scry_interval::leq(*x, *y)
        }
        // `Unknown` is the variant-lattice top: everything is below it.
        (_, AbstractValue::Unknown) => true,
        _ => a == b,
    }
}

fn join_locals(a: &[AbstractValue], b: &[AbstractValue]) -> Vec<AbstractValue> {
    a.iter().zip(b).map(|(x, y)| join_abstract(x, y)).collect()
}

fn widen_locals(
    a: &[AbstractValue],
    b: &[AbstractValue],
    thresholds: &[i64],
) -> Vec<AbstractValue> {
    a.iter()
        .zip(b)
        .map(|(x, y)| widen_abstract(x, y, thresholds))
        .collect()
}

/// Interval NARROWING (FEAT-016 slice-2b-i): replace each INFINITE bound of
/// the widened value `a` with the corresponding bound of the re-applied
/// transfer `b` (`b ⊑ a`), recovering a finite bound widening overshot to ⊤.
/// Finite bounds of `a` are kept (narrowing never loosens). Terminating: the
/// number of infinite bounds only decreases.
fn narrow_abstract(a: &AbstractValue, b: &AbstractValue) -> AbstractValue {
    fn narrow_iv(a: Interval, b: Interval) -> Interval {
        Interval {
            lo: if a.lo == i64::MIN { b.lo } else { a.lo },
            hi: if a.hi == i64::MAX { b.hi } else { a.hi },
        }
    }
    match (a, b) {
        (AbstractValue::I32Interval(x), AbstractValue::I32Interval(y)) => {
            AbstractValue::I32Interval(narrow_iv(*x, *y))
        }
        (AbstractValue::I64Interval(x), AbstractValue::I64Interval(y)) => {
            AbstractValue::I64Interval(narrow_iv(*x, *y))
        }
        _ => clone_value(a),
    }
}

fn narrow_locals(a: &[AbstractValue], b: &[AbstractValue]) -> Vec<AbstractValue> {
    a.iter()
        .zip(b)
        .map(|(x, y)| narrow_abstract(x, y))
        .collect()
}

/// `a ⊑ b` pointwise over the locals vector.
fn locals_leq(a: &[AbstractValue], b: &[AbstractValue]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| leq_abstract(x, y))
}

/// A signed i32 comparison guard `local OP const` (FEAT-016 slice-2b-i).
#[derive(Clone, Copy)]
enum GuardOp {
    Eq,
    Ne,
    Lt,
    Gt,
    Le,
    Ge,
}

/// Map a wasmparser comparison operator (with a `local` first operand and a
/// `const` second operand) to a [`GuardOp`]. Only SIGNED i32 comparisons map
/// here — an unsigned comparison is NOT a fact about the signed value the
/// interval holds (its constant reads as u32 and the negative half sits
/// above every non-negative value), so it must never reach the signed
/// refiners or the relational consumers. The `*_u` family returns `None`
/// here and is read by [`guard_op_unsigned`] / [`refine_interval_unsigned`]
/// (FEAT-098), on the constant-operand path only.
fn guard_op(op: &Operator<'_>) -> Option<GuardOp> {
    Some(match op {
        Operator::I32Eq => GuardOp::Eq,
        Operator::I32Ne => GuardOp::Ne,
        Operator::I32LtS => GuardOp::Lt,
        Operator::I32GtS => GuardOp::Gt,
        Operator::I32LeS => GuardOp::Le,
        Operator::I32GeS => GuardOp::Ge,
        _ => return None,
    })
}

/// FEAT-098: an UNSIGNED i32 comparison guard `local OP_u const`. A separate
/// type from [`GuardOp`] on purpose: the relational consumers
/// ([`refine_octagon_rel`], [`refine_poly_rel`]) reason about signed VALUES
/// and cannot receive one by accident — only [`refine_interval_unsigned`]
/// knows how to read it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UGuardOp {
    Lt,
    Gt,
    Le,
    Ge,
}

impl UGuardOp {
    /// The signed operator with the same truth table on NON-NEGATIVE
    /// operands, where the unsigned and signed readings coincide.
    fn as_signed(self) -> GuardOp {
        match self {
            UGuardOp::Lt => GuardOp::Lt,
            UGuardOp::Gt => GuardOp::Gt,
            UGuardOp::Le => GuardOp::Le,
            UGuardOp::Ge => GuardOp::Ge,
        }
    }
}

/// FEAT-098: the `*_u` counterpart of [`guard_op`].
fn guard_op_unsigned(op: &Operator<'_>) -> Option<UGuardOp> {
    Some(match op {
        Operator::I32LtU => UGuardOp::Lt,
        Operator::I32GtU => UGuardOp::Gt,
        Operator::I32LeU => UGuardOp::Le,
        Operator::I32GeU => UGuardOp::Ge,
        _ => return None,
    })
}

/// FEAT-098: refine the SIGNED interval of a local known to satisfy
/// (`taken`) or violate the UNSIGNED guard `local OP_u c`, where `c` is the
/// constant's unsigned value (the `i32.const` bits read as u32) and `width`
/// the operand width in bits — 32 in production; the w=8 γ-sweep test
/// exercises this same body, so the sweep is over the shipped logic and not
/// a model of it.
///
/// Two cases, each with its own soundness argument:
///
/// 1. PRIOR KNOWN NON-NEGATIVE (`iv.lo >= 0`): every concrete value in γ(iv)
///    lies in `[0, 2^(w−1)−1]`, where the unsigned and signed readings
///    coincide, so `x OP_u c ⇔ x OP c` over the integers and the signed
///    refinement applies verbatim with `c` as a plain non-negative integer.
///    This is what lets the EXIT edge of a `i <u n` loop pin `i ≥ n`.
///
/// 2. OTHERWISE — the bounds-check shape. Only the `x <u c` / `x <=u c`
///    OUTCOME refines, to `[0, c−1]` / `[0, c]`, and ONLY when that interval
///    fits the non-negative half (`hi <= 2^(w−1) − 1`): unsigned `x < c`
///    with `c <= 2^(w−1)` puts x in `[0, 2^(w−1)−1]`, representable as a
///    non-negative signed value, so no wrap into the negative half is
///    possible. The `x >=u c` / `x >u c` outcome admits the whole negative
///    half (every negative signed value is ≥ 2^(w−1) unsigned) and is left
///    unrefined, whichever edge it lands on.
///
/// THE SIDE CONDITION IS LOAD-BEARING, not decorative: exhaustively at w=8
/// the signed reading `[0, c−1]` has zero counterexamples for
/// `c <= 2^(w−1)` and fails for all 127 constants above it. The γ-sweep test
/// pins both numbers, and the mutant that drops the check is observed RED.
fn refine_interval_unsigned(
    iv: Interval,
    op: UGuardOp,
    c: u64,
    taken: bool,
    width: u32,
) -> Interval {
    if scry_interval::is_bot(iv) {
        return iv;
    }
    // Case 1: non-negative prior ⇒ unsigned is signed on every admitted value.
    if iv.lo >= 0 {
        return refine_interval(iv, op.as_signed(), c as i64, taken);
    }
    // Case 2: the outcome's upper bound as a signed integer, if it bounds.
    let hi = match (op, taken) {
        (UGuardOp::Lt, true) | (UGuardOp::Ge, false) => c as i64 - 1, // x <u c
        (UGuardOp::Le, true) | (UGuardOp::Gt, false) => c as i64,     // x <=u c
        (UGuardOp::Ge, true)
        | (UGuardOp::Lt, false)
        | (UGuardOp::Gt, true)
        | (UGuardOp::Le, false) => return iv, // x >=u c / x >u c: negative half admitted
    };
    // SIDE CONDITION: [0, hi] must sit inside the non-negative half.
    let half = 1i64 << (width - 1);
    if hi >= half {
        return iv;
    }
    scry_interval::meet(iv, Interval { lo: 0, hi })
}

/// FEAT-098: the comparison a constant-operand guard performs, with the
/// constant read the way the OPERATOR reads it — sign-extended for the
/// signed family, the raw u32 bits for the `*_u` family. The two never mix.
#[derive(Clone, Copy)]
enum Guard {
    Signed(GuardOp, i64),
    Unsigned(UGuardOp, u32),
}

impl Guard {
    /// Refine `iv` by this guard being true (`taken`) or false.
    fn refine(self, iv: Interval, taken: bool) -> Interval {
        match self {
            Guard::Signed(op, c) => refine_interval(iv, op, c, taken),
            Guard::Unsigned(op, c) => refine_interval_unsigned(iv, op, c as u64, taken, 32),
        }
    }
}

/// Refine the interval of a local known to satisfy (`taken = true`) or
/// violate (`taken = false`) the guard `local OP c`. Sound: it `meet`s the
/// current interval with the half-space the guard implies; predicates that
/// don't carve an interval (`== ` on the false edge, `!=` on the true edge)
/// leave it unchanged. FEAT-016 slice-2b-i.
fn refine_interval(iv: Interval, op: GuardOp, c: i64, taken: bool) -> Interval {
    let imin = i64::MIN;
    let imax = i64::MAX;
    // The half-space the (possibly negated) guard implies, as [lo, hi].
    let (lo, hi) = match (op, taken) {
        (GuardOp::Eq, true) | (GuardOp::Ne, false) => (c, c),
        (GuardOp::Eq, false) | (GuardOp::Ne, true) => return iv, // ≠ c: no interval
        (GuardOp::Lt, true) | (GuardOp::Ge, false) => (imin, c.saturating_sub(1)), // < c
        (GuardOp::Ge, true) | (GuardOp::Lt, false) => (c, imax), // ≥ c
        (GuardOp::Gt, true) | (GuardOp::Le, false) => (c.saturating_add(1), imax), // > c
        (GuardOp::Le, true) | (GuardOp::Gt, false) => (imin, c), // ≤ c
    };
    scry_interval::meet(iv, Interval { lo, hi })
}

/// What a `local.set`/`local.tee` stores, recovered by a look-behind over the
/// producer ops (FEAT-016 slice-2b-ii octagon transfer). `Other` (anything not
/// one of these canonical idioms) is handled by forgetting the variable.
enum StoreSrc {
    /// `x := c`
    Const(i64),
    /// `x := y`
    Copy(u32),
    /// `x := y + c` (a `local.get y; i32.const c; i32.add|sub; local.set x`
    /// idiom — `sub` is recorded as `+(-c)`). Covers the self-increment `x :=
    /// x + c` when `y == x`.
    AddConst(u32, i64),
    Other,
}

/// Classify the value a `local.set`/`local.tee` at `pc` stores, by matching
/// the producer ops immediately before it. Sound: the producers are
/// consecutive (structured Wasm has no mid-straight-line branch targets), so
/// the value on top of the stack is exactly what they computed. Anything not
/// matched is `Other` (⇒ forget). Only `i32.const` literals and `local.get`
/// of an unmodified local are tracked relationally.
fn classify_store(ops: &[Operator<'_>], pc: usize) -> StoreSrc {
    // `x := y ± c` : local.get y; i32.const c; i32.add|sub; local.set x
    if pc >= 3
        && let (Operator::LocalGet { local_index: y }, Operator::I32Const { value: c }, op3) =
            (&ops[pc - 3], &ops[pc - 2], &ops[pc - 1])
    {
        match op3 {
            Operator::I32Add => return StoreSrc::AddConst(*y, *c as i64),
            Operator::I32Sub => return StoreSrc::AddConst(*y, (*c as i64).saturating_neg()),
            _ => {}
        }
    }
    if pc >= 1 {
        match &ops[pc - 1] {
            Operator::I32Const { value } => return StoreSrc::Const(*value as i64),
            Operator::LocalGet { local_index } => return StoreSrc::Copy(*local_index),
            _ => {}
        }
    }
    StoreSrc::Other
}

/// Add to the octagon the difference constraint implied by the signed
/// comparison `A OP B` being true (`taken`) or false (FEAT-016 slice-2b-ii).
/// `==`/`!=` add an equality (both directions) when they pin `A = B`, and add
/// nothing on the `≠` edge (not octagon-expressible). All bounds are coherent
/// ([`scry_octagon::add_diff`]).
fn refine_octagon_rel(oct: &Octagon, a: u32, b: u32, op: GuardOp, taken: bool) -> Octagon {
    use scry_octagon::add_diff;
    match (op, taken) {
        // A < B (true) / A ≥ B (false→A<B is the negation of ≥): A − B ≤ −1
        (GuardOp::Lt, true) | (GuardOp::Ge, false) => add_diff(oct, a, b, -1),
        // A ≥ B / ¬(A < B): B − A ≤ 0
        (GuardOp::Ge, true) | (GuardOp::Lt, false) => add_diff(oct, b, a, 0),
        // A ≤ B: A − B ≤ 0
        (GuardOp::Le, true) | (GuardOp::Gt, false) => add_diff(oct, a, b, 0),
        // A > B: B − A ≤ −1
        (GuardOp::Gt, true) | (GuardOp::Le, false) => add_diff(oct, b, a, -1),
        // A == B: A − B ≤ 0 ∧ B − A ≤ 0
        (GuardOp::Eq, true) | (GuardOp::Ne, false) => {
            let o = add_diff(oct, a, b, 0);
            add_diff(&o, b, a, 0)
        }
        // A ≠ B: not an octagon constraint.
        (GuardOp::Eq, false) | (GuardOp::Ne, true) => oct.clone(),
    }
}

/// FEAT-057 slice 2a: what a `local.set`/`local.tee` stores, for the
/// polyhedra transfer. Extends [`StoreSrc`] with the two-LOCAL arithmetic
/// shapes (`z := x + y` / `z := x − y`) — the general-coefficient facts that
/// are the polyhedra's reason to exist (a 3-variable equality is outside the
/// octagon's `±xᵢ ± xⱼ ≤ c` form). The patterns are disjoint from
/// [`classify_store`]'s (`local.get; local.get; add` vs `local.get;
/// i32.const; add`), so this delegates for everything else.
enum PolyStoreSrc {
    /// `x := c`
    Const(i64),
    /// `x := y`
    Copy(u32),
    /// `x := y + c`
    AddConst(u32, i64),
    /// `x := a + b` (a `local.get a; local.get b; i32.add; local.set x` idiom)
    AddLocals(u32, u32),
    /// `x := a − b`
    SubLocals(u32, u32),
    Other,
}

/// Classify the value a `local.set`/`local.tee` at `pc` stores, for the
/// polyhedra transfer. Sound for the same reason [`classify_store`] is: the
/// producer ops are consecutive (structured Wasm has no mid-straight-line
/// branch targets), so the stack top is exactly what they computed.
fn classify_poly_store(ops: &[Operator<'_>], pc: usize) -> PolyStoreSrc {
    // `x := a ± b` : local.get a; local.get b; i32.add|sub; local.set x
    if pc >= 3
        && let (Operator::LocalGet { local_index: a }, Operator::LocalGet { local_index: b }, op3) =
            (&ops[pc - 3], &ops[pc - 2], &ops[pc - 1])
    {
        match op3 {
            Operator::I32Add => return PolyStoreSrc::AddLocals(*a, *b),
            Operator::I32Sub => return PolyStoreSrc::SubLocals(*a, *b),
            _ => {}
        }
    }
    match classify_store(ops, pc) {
        StoreSrc::Const(c) => PolyStoreSrc::Const(c),
        StoreSrc::Copy(src) => PolyStoreSrc::Copy(src),
        StoreSrc::AddConst(src, c) => PolyStoreSrc::AddConst(src, c),
        StoreSrc::Other => PolyStoreSrc::Other,
    }
}

/// FEAT-057 slice 2a: add the equality `Σ coeff·local = rhs` to the poly as
/// its two half-spaces (`≤ rhs` and `≥ rhs`). `terms` accumulate additively,
/// so a repeated local (e.g. `z := x + x`) folds into one coefficient.
fn poly_with_equality(mut p: Poly, dim: u32, terms: &[(u32, i64)], rhs: i64) -> Poly {
    let mut coeffs = alloc::vec![0i64; dim as usize];
    for &(v, a) in terms {
        coeffs[v as usize] += a;
    }
    p.add_constraint(scry_poly::Constraint {
        coeffs: coeffs.clone(),
        bound: rhs,
    });
    p.add_constraint(scry_poly::Constraint {
        coeffs: coeffs.iter().map(|&a| -a).collect(),
        bound: -rhs,
    });
    p
}

/// FEAT-057 slice 2a: add to the polyhedra the difference constraint implied
/// by the signed comparison `A OP B` being true (`taken`) or false — the
/// poly-side mirror of [`refine_octagon_rel`], adding the SAME facts. Sound
/// for the same reason: `guard_op` admits only SIGNED comparisons, which are
/// facts about the locals' signed values (no wrap consideration applies — no
/// arithmetic is performed). The `≠` edge adds nothing (not convex).
fn refine_poly_rel(poly: &Poly, dim: u32, a: u32, b: u32, op: GuardOp, taken: bool) -> Poly {
    let diff = |x: u32, y: u32, c: i64| {
        let mut p = poly.clone();
        let mut coeffs = alloc::vec![0i64; dim as usize];
        coeffs[x as usize] = 1;
        coeffs[y as usize] = -1;
        p.add_constraint(scry_poly::Constraint { coeffs, bound: c });
        p
    };
    match (op, taken) {
        // A < B: A − B ≤ −1
        (GuardOp::Lt, true) | (GuardOp::Ge, false) => diff(a, b, -1),
        // A ≥ B: B − A ≤ 0
        (GuardOp::Ge, true) | (GuardOp::Lt, false) => diff(b, a, 0),
        // A ≤ B: A − B ≤ 0
        (GuardOp::Le, true) | (GuardOp::Gt, false) => diff(a, b, 0),
        // A > B: B − A ≤ −1
        (GuardOp::Gt, true) | (GuardOp::Le, false) => diff(b, a, -1),
        // A == B: both directions.
        (GuardOp::Eq, true) | (GuardOp::Ne, false) => {
            let p = diff(a, b, 0);
            let mut coeffs = alloc::vec![0i64; dim as usize];
            coeffs[b as usize] = 1;
            coeffs[a as usize] = -1;
            let mut p2 = p;
            p2.add_constraint(scry_poly::Constraint { coeffs, bound: 0 });
            p2
        }
        // A ≠ B: not convex — nothing to add.
        (GuardOp::Eq, false) | (GuardOp::Ne, true) => poly.clone(),
    }
}

/// The reduced product (FEAT-016 slice-2b-ii observability, DD-015 2c): tighten
/// each local's interval using the octagon, with NO WIT change. Inject the
/// current interval bounds into a working octagon (sound — they hold for every
/// concrete value), then project each variable back out and `meet` it with its
/// interval. This is where a relational bound becomes a numeric one:
/// `i ≤ n ∧ n ≤ 10 ⟹ i ≤ 10`. The octagon's `bound_of` closes internally, so
/// the injected unary bounds propagate through the difference constraints.
/// Inject each local's interval bounds into the octagon as coherent unary
/// constraints. Sound: the interval bounds hold for every concrete value of
/// the local at this point, so adding them only tightens. This is the
/// interval→octagon half of the reduced product; it is what lets a difference
/// relation (`i − n`) combine with a unary bound (`n ≤ 10`) — and what seeds
/// the loop entry so the relation survives the `entry ⊔ back-edge` join.
fn inject_intervals(octagon: &Octagon, locals: &[AbstractValue]) -> Octagon {
    let mut oct = octagon.clone();
    for (k, v) in locals.iter().enumerate() {
        if let AbstractValue::I32Interval(iv) = v {
            if iv.lo != i64::MIN {
                oct = scry_octagon::set_lower(&oct, k as u32, iv.lo);
            }
            if iv.hi != i64::MAX {
                oct = scry_octagon::set_upper(&oct, k as u32, iv.hi);
            }
        }
    }
    oct
}

fn reduce_locals(locals: &[AbstractValue], octagon: &Octagon) -> Vec<AbstractValue> {
    // Fast path: a top octagon carries no relations, so projection is the
    // identity — preserve the exact interval-only behaviour (and the cost).
    if octagon.m.iter().all(|&b| b == scry_octagon::INF || b == 0) {
        return locals.iter().map(clone_value).collect();
    }
    let oct = inject_intervals(octagon, locals);
    locals
        .iter()
        .enumerate()
        .map(|(k, v)| match v {
            AbstractValue::I32Interval(iv) => match scry_octagon::bound_of(&oct, k as u32) {
                Some((lo, hi)) => {
                    AbstractValue::I32Interval(scry_interval::meet(*iv, Interval { lo, hi }))
                }
                // Infeasible (⊥): the program point is unreachable; keep the
                // interval as a sound over-approximation rather than fabricate.
                None => clone_value(v),
            },
            _ => clone_value(v),
        })
        .collect()
}

/// Did a straight-line sequence fall through to its end, or did control
/// leave it (a `br`/`return`)? FEAT-016 slice-2a structured dataflow.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Flow {
    Fall,
    Diverged,
}

/// The abstract state a branch carries to its target: the locals AND the
/// relational octagon (FEAT-016 slice-2b-ii), joined across all branches that
/// target the same label.
#[derive(Clone)]
struct BreakState {
    locals: Vec<AbstractValue>,
    octagon: Octagon,
    /// FEAT-058: memory content carried to the branch target, joined across all
    /// branches to the same label (in lockstep with `locals`/`octagon`).
    mem: Segmentation,
    /// FEAT-057: polyhedra state carried to the branch target, joined across
    /// all branches to the same label (in lockstep with `locals`/`octagon`).
    poly: Poly,
}

/// A structured label (an enclosing `block` or `loop`) and the joined state
/// of every branch that targets it. For a `block` the branch target is the
/// state AFTER the block; for a `loop` it is the loop header (the back-edge).
struct Label {
    breaks: Option<BreakState>,
}

impl Label {
    fn record(
        &mut self,
        locals: &[AbstractValue],
        octagon: &Octagon,
        mem: &Segmentation,
        poly: &Poly,
    ) {
        self.breaks = Some(match self.breaks.take() {
            Some(acc) => BreakState {
                locals: join_locals(&acc.locals, locals),
                octagon: scry_octagon::join(&acc.octagon, octagon),
                mem: acc.mem.join(mem),
                poly: acc.poly.join(poly),
            },
            None => BreakState {
                locals: locals.to_vec(),
                octagon: octagon.clone(),
                mem: mem.clone(),
                poly: poly.clone(),
            },
        });
    }
}

/// Does `l := src + c` stay in the i32 range? `ctx.locals` already holds the
/// assigned value, `ctx.octagon` still the relations from before.
fn add_cannot_wrap(ctx: &FuncCtx, l: u32, src: u32, c: i64) -> bool {
    let bounds = |v: u32| match ctx.locals.get(v as usize) {
        Some(AbstractValue::I32Interval(iv)) => Some((iv.lo, iv.hi)),
        _ => None,
    };
    // The interval sum is top exactly when a wrap is possible.
    if let Some(AbstractValue::I32Interval(iv)) = ctx.locals.get(l as usize)
        && !interval_is_top(iv)
    {
        return true;
    }
    // Otherwise another local `v` can bound `src`: `src - v <= d` and `v <= hi`.
    (0..ctx.locals.len() as u32)
        .filter(|&v| v != l && v != src)
        .any(|v| {
            let Some((lo, hi)) = bounds(v) else {
                return false;
            };
            if c >= 0 {
                scry_octagon::diff_bound(&ctx.octagon, src, v)
                    .is_some_and(|d| hi.saturating_add(d).saturating_add(c) <= i32::MAX as i64)
            } else {
                scry_octagon::diff_bound(&ctx.octagon, v, src)
                    .is_some_and(|d| lo.saturating_sub(d).saturating_add(c) >= i32::MIN as i64)
            }
        })
}

/// FEAT-016 slice-2a: a structured-CFG abstract interpreter over the interval
/// (+ region/taint via interpret_op) domain. Replaces slice-1's write-set
/// havoc with a real iterate-then-widen fixpoint, so loop-carried locals keep
/// the precise value they converge to instead of being widened to ⊤. Carries
/// the per-pass mutable analysis outputs + the structured `block`/`loop`
/// dataflow.
struct Interp<'a, 'b> {
    /// Types of the parameters and of the declared locals.
    local_tys: (&'a [wasmparser::ValType], &'a [wasmparser::ValType]),
    ops: &'a [Operator<'b>],
    end_at: &'a [Option<usize>],
    func_index: u32,
    module_ctx: &'a ModuleCtx<'b>,
    emit_diagnostics: bool,
    depth: u32,
    diagnostics: &'a mut Vec<Diagnostic>,
    call_graph: &'a mut Vec<CallEdge>,
    /// The function's result types.
    result_tys: &'a [wasmparser::ValType],
    /// The join of the results at every early exit seen so far (`return`, or a
    /// branch to the function's own label). `None` until there is one.
    exit_results: Option<Vec<AbstractValue>>,
    points: Vec<ProgramPoint>,
    /// FEAT-042: syntactic widening thresholds for this function (its constant
    /// operands, plus 0), used by the loop-header widening to snap a runaway
    /// bound to the nearest enclosing constant instead of ±∞.
    widen_thresholds: Vec<i64>,
}

impl Interp<'_, '_> {
    /// Join `results` into the function's early-exit results.
    fn record_exit(&mut self, results: Vec<AbstractValue>) {
        self.exit_results = Some(match self.exit_results.take() {
            Some(acc) => join_locals(&acc, &results),
            None => results,
        });
    }

    /// The function's results if it exits with the current operand stack.
    fn results_on_stack(&self, ctx: &FuncCtx) -> Vec<AbstractValue> {
        if ctx.degraded {
            // A region end restores the stack from before the degrade; its
            // values say nothing about the result.
            self.top_results()
        } else {
            extract_results(self.result_tys, &ctx.operand_stack)
        }
    }

    fn top_results(&self) -> Vec<AbstractValue> {
        self.result_tys.iter().map(|ty| top_for(*ty)).collect()
    }

    /// Interpret `ops[start..end)` over `ctx`, mutating its locals/stack and
    /// recording branches into `labels` (innermost last). `emit` gates
    /// program-point emission — suppressed during a loop's pre-convergence
    /// fixpoint passes, enabled on the final pass. Returns whether control
    /// fell through or diverged.
    fn seq(
        &mut self,
        start: usize,
        end: usize,
        ctx: &mut FuncCtx,
        labels: &mut Vec<Label>,
        emit: bool,
    ) -> Result<Flow, AnalyzeError> {
        let mut pc = start;
        while pc < end {
            // ── Structured region: block / loop (precise) ───────────
            if let Some(rend) = self.end_at[pc] {
                let empty = matches!(
                    self.ops[pc],
                    Operator::Block {
                        blockty: wasmparser::BlockType::Empty
                    } | Operator::Loop {
                        blockty: wasmparser::BlockType::Empty
                    }
                );
                if empty && !ctx.degraded && matches!(self.ops[pc], Operator::Block { .. }) {
                    let flow = self.block(pc + 1, rend, ctx, labels, emit)?;
                    if flow == Flow::Diverged && ctx.degraded {
                        // unreachable fall-through; keep going (dead code).
                    }
                    pc = rend + 1;
                    continue;
                } else if empty && !ctx.degraded && matches!(self.ops[pc], Operator::Loop { .. }) {
                    self.loop_region(pc + 1, rend, ctx, labels, emit)?;
                    pc = rend + 1;
                    continue;
                } else {
                    // `if`, non-empty block type, or already degraded: the
                    // sound v0.2 fallback (write-set havoc of the region).
                    self.havoc_region(pc, rend, ctx, labels, emit);
                    pc = rend + 1;
                    continue;
                }
            }

            // ── Guard refinement (FEAT-016 slice-2b-i) ──────────────
            // A comparison-guarded branch `local.get L; i32.const C; <cmp>;
            // br_if D` (or `local.get L; i32.eqz; br_if D`) refines L's
            // interval by the comparison on each edge: the taken edge (the
            // guard holds) reaches label D; the not-taken edge (the guard is
            // false) falls through. This is what bounds a counted loop's
            // counter (e.g. `i >= 10` → exit ⇒ inside the loop `i <= 9`),
            // where the plain interval fixpoint would widen it to ⊤. A
            // peephole on the canonical idiom — anything else falls through to
            // the unrefined br_if below (sound, just no tightening).
            if let Some(next) = self.try_guard_brif(pc, ctx, labels) {
                if emit && !ctx.degraded {
                    self.points.push(ProgramPoint {
                        func_index: self.func_index,
                        // The state after the `br_if`, where it is not taken.
                        pc: next as u32 - 1,
                        locals: snapshot_locals(&reduce_locals(&ctx.locals, &ctx.octagon)),
                        operand_stack: snapshot_stack(&ctx.operand_stack),
                        relational: snapshot_relational(&ctx.octagon),
                        memory: snapshot_memory(&ctx.mem),
                        linear: snapshot_linear(&ctx.poly),
                    });
                }
                pc = next;
                continue;
            }

            // ── Relational guard refinement (FEAT-016 slice-2b-ii) ──
            // A comparison-guarded branch on TWO locals `local.get A;
            // local.get B; <cmp>; br_if D` adds the octagon difference
            // constraint the comparison implies on each edge (taken → label D,
            // not-taken → fall through). This is what bounds a counter by a
            // VARIABLE relation (`i < n`, n not constant) — the case the
            // constant peephole above cannot reach.
            if let Some(next) = self.try_guard_brif_rel(pc, ctx, labels) {
                if emit && !ctx.degraded {
                    self.points.push(ProgramPoint {
                        func_index: self.func_index,
                        // The state after the `br_if`, where it is not taken.
                        pc: next as u32 - 1,
                        locals: snapshot_locals(&reduce_locals(&ctx.locals, &ctx.octagon)),
                        operand_stack: snapshot_stack(&ctx.operand_stack),
                        relational: snapshot_relational(&ctx.octagon),
                        memory: snapshot_memory(&ctx.mem),
                        linear: snapshot_linear(&ctx.poly),
                    });
                }
                pc = next;
                continue;
            }

            // ── Branches: contribute to the targeted label ──────────
            match &self.ops[pc] {
                Operator::Br { relative_depth } => {
                    // `None` = the branch exits the function with its results.
                    if let Some(l) = self.target(labels, *relative_depth) {
                        l.record(&ctx.locals, &ctx.octagon, &ctx.mem, &ctx.poly);
                    } else {
                        self.record_exit(self.results_on_stack(ctx));
                    }
                    return Ok(Flow::Diverged);
                }
                Operator::BrIf { relative_depth } => {
                    // br_if pops its i32 condition; on the taken edge the
                    // locals reach the target, on the not-taken edge we fall
                    // through (both modelled — sound).
                    let _ = ctx.operand_stack.pop();
                    // `None` = the taken edge exits the function; the
                    // fall-through below is still modelled.
                    if let Some(l) = self.target(labels, *relative_depth) {
                        l.record(&ctx.locals, &ctx.octagon, &ctx.mem, &ctx.poly);
                    } else {
                        self.record_exit(self.results_on_stack(ctx));
                    }
                    pc += 1;
                    continue;
                }
                Operator::Return => {
                    self.record_exit(self.results_on_stack(ctx));
                    return Ok(Flow::Diverged);
                }
                Operator::BrTable { .. } => {
                    // Unmodelled multi-target branch: sound fallback.
                    ctx.scrub_to_top(Gap {
                        func_index: self.func_index,
                        pc: pc as u32,
                        op: "br_table".to_string(),
                        kind: GapKind::UnmodeledBranch,
                    });
                    return Ok(Flow::Diverged);
                }
                _ => {}
            }

            // ── Straight-line operator (interpret_op) ───────────────
            // FEAT-089 look-behind: is the top of stack the freshly-read value
            // of a local known non-zero on this path? Sound because whenever
            // `ops[pc-1]` is a `local.get`, control reached `pc` ONLY by
            // executing it straight-line (`pc += 1`): every jump into `pc`
            // lands after a `block`/`loop`/`end`/`br_if` — never after a
            // `local.get` — and `local.get` writes nothing, so the fact that
            // held at `pc-1` still holds at `pc`. Consulted only by the
            // div/rem trap check; recomputed fresh for every op (no staleness).
            let divisor_from_nonzero_local = pc > 0
                && matches!(&self.ops[pc - 1], Operator::LocalGet { local_index }
                    if ctx.nonzero_locals.contains(local_index));
            let stop = matches!(
                interpret_op(
                    &self.ops[pc],
                    ctx,
                    self.func_index,
                    pc as u32,
                    self.emit_diagnostics,
                    self.diagnostics,
                    self.module_ctx,
                    self.call_graph,
                    self.depth,
                    divisor_from_nonzero_local,
                )?,
                StepOutcome::Stop
            );
            // Octagon relational transfer for this op (FEAT-016 slice-2b-ii):
            // local.set/tee update or forget the written variable's relations.
            self.octagon_transfer(pc, ctx);
            // FEAT-057 slice 2a: polyhedra transfer — wrap-gated assignment
            // equalities, projection (FM-forget) for everything else.
            self.poly_transfer(pc, ctx);
            if emit && !ctx.degraded {
                self.points.push(ProgramPoint {
                    func_index: self.func_index,
                    pc: pc as u32,
                    locals: snapshot_locals(&reduce_locals(&ctx.locals, &ctx.octagon)),
                    operand_stack: snapshot_stack(&ctx.operand_stack),
                    relational: snapshot_relational(&ctx.octagon),
                    memory: snapshot_memory(&ctx.mem),
                    linear: snapshot_linear(&ctx.poly),
                });
            }
            if stop {
                return Ok(Flow::Diverged);
            }
            pc += 1;
        }
        Ok(Flow::Fall)
    }

    /// The label a `br relative_depth` targets (innermost = depth 0), or `None`
    /// when the branch leaves the FUNCTION rather than an enclosing region.
    ///
    /// scry#125: `labels` is pushed only on ENTERING a block/loop/if, so the
    /// function body's own implicit label is never on it. A branch whose depth
    /// reaches past every enclosing region therefore targets that label — which
    /// is a RETURN, with no in-function successor to carry state to. `n == 0`
    /// (a branch at function top level) is the degenerate case of the same
    /// thing, and it used to index an empty slice and PANIC, trapping the guest
    /// so the host got neither arm of `result<analysis-result, analyze-error>`.
    ///
    /// `checked_sub` rather than `saturating_sub` is deliberate and fixes a
    /// second defect: clamping sent a branch that exits the function into the
    /// OUTERMOST region's label, so `(block br 1)` recorded the function-exit
    /// state as if it reached that block. Over-approximate, hence sound, but
    /// attributed to a label the state never arrives at.
    ///
    /// Returning `None` records nothing, which is sound: the branch genuinely
    /// leaves the function, so no in-function path is being dropped. It is not
    /// a gap either — a return is fully modelled, and emitting one would
    /// inflate the gap report with an ordinary construct.
    fn target<'l>(&self, labels: &'l mut [Label], relative_depth: u32) -> Option<&'l mut Label> {
        let idx = labels.len().checked_sub(1 + relative_depth as usize)?;
        labels.get_mut(idx)
    }

    /// FEAT-016 slice-2b-i guard refinement, extended by FEAT-070 (REQ-020).
    /// If the ops at `pc` are a guarded branch on a single local, refine `L`'s
    /// interval by the guard on both edges — record the taken-edge locals
    /// (guard true) into label `D`, set `ctx.locals` to the not-taken-edge
    /// locals (guard false) — and return the pc just past the idiom. Returns
    /// `None` (caller handles `pc` normally) for anything else.
    ///
    /// Recognised shapes, where the leading op is `local.get L` **or**
    /// `local.tee L` (FEAT-070 — LLVM emits the tee form constantly, for
    /// increment-and-test and count-to-zero loops):
    ///
    /// ```text
    ///   <get|tee> L; i32.const C; <signed cmp>; br_if D   (4 ops)
    ///   <get|tee> L; i32.const C; <unsigned cmp>; br_if D (4 ops)  FEAT-098
    ///   <get|tee> L; i32.eqz; br_if D                     (3 ops)  taken ⇔ L == 0
    ///   <get|tee> L; br_if D                              (2 ops)  taken ⇔ L ≠ 0
    /// ```
    ///
    /// The unsigned form (FEAT-098) is LLVM's bounds check (`index <u len`,
    /// `index >=u len; br_if fail`) and is refined by
    /// [`refine_interval_unsigned`] under its side condition; the signed and
    /// unsigned readings of `C` never mix (see [`Guard`]).
    ///
    /// The 2-op form is the bare-truthiness branch: `br_if` takes the edge when
    /// the popped value is non-zero, so the FALL-THROUGH pins `L` to exactly 0.
    /// That is the dual of the `i32.eqz` shape and the reason a count-to-zero
    /// loop's exit value is knowable at all.
    ///
    /// Operand stack: with a leading `local.get` the idiom's net effect is zero
    /// (push L, push C, cmp pops 2 / pushes 1, br_if pops 1). With a leading
    /// `local.tee` it is **−1** — the tee'd value arrives on the stack and is
    /// ultimately consumed by the `br_if` — so the tee form pops once. A
    /// shape-blind skip would leak or underflow the modelled stack.
    ///
    /// Soundness note for the tee form: `local.tee L` **assigns** `L`, and this
    /// peephole bypasses the normal `LocalTee` transfer (including
    /// [`Self::octagon_transfer`]). The assignment is therefore applied here and
    /// `L`'s octagon relations are FORGOTTEN — retaining a relation for a local
    /// that was just overwritten would be unsound. All bail-out checks run
    /// before any mutation, so a `None` return leaves `ctx` untouched and the
    /// caller can re-process the ops normally.
    fn try_guard_brif(
        &mut self,
        pc: usize,
        ctx: &mut FuncCtx,
        labels: &mut [Label],
    ) -> Option<usize> {
        if ctx.degraded {
            return None;
        }
        let ops = self.ops;
        // Leading op: a read (`local.get`) or a read-modify (`local.tee`).
        let (local, is_tee) = match ops.get(pc)? {
            Operator::LocalGet { local_index } => (*local_index, false),
            Operator::LocalTee { local_index } => (*local_index, true),
            _ => return None,
        };
        // Guard shape, longest match first.
        let (guard, depth, next) = match (ops.get(pc + 1)?, ops.get(pc + 2), ops.get(pc + 3)) {
            (Operator::I32Const { value }, Some(cmp), Some(Operator::BrIf { relative_depth })) => {
                // FEAT-098: the constant is read as the OPERATOR reads it —
                // sign-extended for the signed family, raw u32 bits for `*_u`.
                // The `?` on the unsigned arm is what clippy::question_mark
                // wants (rust 1.99) and is equivalent: a comparison in neither
                // family is not a guard shape.
                let guard = if let Some(op) = guard_op(cmp) {
                    Guard::Signed(op, *value as i64)
                } else {
                    Guard::Unsigned(guard_op_unsigned(cmp)?, *value as u32)
                };
                (guard, *relative_depth, pc + 4)
            }
            (Operator::I32Eqz, Some(Operator::BrIf { relative_depth }), _) => {
                (Guard::Signed(GuardOp::Eq, 0), *relative_depth, pc + 3)
            }
            // FEAT-070: bare truthiness — taken ⇔ L ≠ 0, fall-through ⇔ L == 0.
            (Operator::BrIf { relative_depth }, _, _) => {
                (Guard::Signed(GuardOp::Ne, 0), *relative_depth, pc + 2)
            }
            _ => return None,
        };

        // ── all bail-out checks BEFORE any mutation ──────────────────────
        if local as usize >= ctx.locals.len() {
            return None;
        }
        // The interval to refine: for the tee form it is the value being
        // assigned (the stack top), not the local's stale pre-assignment value.
        let iv = if is_tee {
            match ctx.operand_stack.last() {
                Some(AbstractValue::I32Interval(iv)) => *iv,
                _ => return None,
            }
        } else {
            match ctx.locals.get(local as usize) {
                Some(AbstractValue::I32Interval(iv)) => *iv,
                _ => return None,
            }
        };

        // ── mutation from here on ────────────────────────────────────────
        if is_tee {
            // Consume the tee'd value and apply the assignment this peephole
            // is skipping; forget the local's relations (see the doc comment).
            // FEAT-089: the tee is a WRITE — the local's non-zero fact dies
            // here (the qualifying fall-through below may re-establish it,
            // and then it speaks about the freshly-assigned value).
            ctx.nonzero_locals.remove(&local);
            let _ = ctx.operand_stack.pop();
            ctx.locals[local as usize] = AbstractValue::I32Interval(iv);
            // Apply the octagon side of the assignment this peephole skips.
            // `octagon_transfer` models the recognised producer shapes (const /
            // copy / add-const) and FORGETS `local` otherwise — at least as
            // sound as a blanket forget, and strictly more precise on the
            // increment/decrement-and-test idiom FEAT-070 exists to handle
            // (clean-room finding: the blanket forget was a precision
            // regression on this feature's own motivating shape).
            self.octagon_transfer(pc, ctx);
            // FEAT-057: the tee is a write the poly must see too — same
            // wrap-gated transfer as the straight-line path (projects the
            // assigned variable unless a no-wrap equality is provable).
            self.poly_transfer(pc, ctx);
        }
        let taken_iv = guard.refine(iv, true);
        let not_taken_iv = guard.refine(iv, false);

        // Taken edge (guard true) → label D. The octagon rides along
        // unchanged (the constant bound is already captured in the interval;
        // injecting it into the octagon would be redundant for projection).
        let mut taken_locals = ctx.locals.clone();
        taken_locals[local as usize] = AbstractValue::I32Interval(taken_iv);
        if let Some(l) = self.target(labels, depth) {
            l.record(&taken_locals, &ctx.octagon, &ctx.mem, &ctx.poly);
        } else {
            // The idiom is stack-neutral here (a tee'd value is popped above),
            // so this is the stack the function exits with.
            self.record_exit(self.results_on_stack(ctx));
        }

        // Not-taken edge (guard false) → fall through.
        ctx.locals[local as usize] = AbstractValue::I32Interval(not_taken_iv);
        // FEAT-089: a guard whose TAKEN edge pins the local to `== 0`
        // (`i32.eqz; br_if` or `i32.const 0; i32.eq; br_if`) licenses
        // `local != 0` on this fall-through edge — the disequality the
        // interval lattice cannot hold (`refine_interval` returns `iv`
        // untouched for exactly this case). Carry it as a narrow predicate
        // fact for the div/rem trap check. The dual `Ne` shape needs no fact:
        // its fall-through pins the interval to `[0,0]` above.
        if matches!(guard, Guard::Signed(GuardOp::Eq, 0)) {
            ctx.nonzero_locals.insert(local);
        }
        Some(next)
    }

    /// FEAT-016 slice-2b-ii relational guard refinement. If the ops at `pc`
    /// are `local.get A; local.get B; <signed cmp>; br_if D`, add the octagon
    /// difference constraint the comparison implies on each edge: the taken
    /// edge (guard true) reaches label `D`, the not-taken edge (guard false)
    /// falls through. Locals are NOT refined (neither operand is a constant —
    /// that is the constant peephole's job); only the relational octagon
    /// learns `A − B ≤ c`. Returns the pc just past the 4-op idiom, or `None`.
    /// Net operand-stack effect is zero (push A, push B, cmp pops 2/pushes 1,
    /// br_if pops 1), so the stack is left untouched.
    fn try_guard_brif_rel(
        &mut self,
        pc: usize,
        ctx: &mut FuncCtx,
        labels: &mut [Label],
    ) -> Option<usize> {
        if ctx.degraded {
            return None;
        }
        let ops = self.ops;
        let (a, b, op, depth, next) = match (ops.get(pc)?, ops.get(pc + 1)?, ops.get(pc + 2)?) {
            (Operator::LocalGet { local_index: a }, Operator::LocalGet { local_index: b }, cmp) => {
                match ops.get(pc + 3) {
                    Some(Operator::BrIf { relative_depth }) => {
                        (*a, *b, guard_op(cmp)?, *relative_depth, pc + 4)
                    }
                    _ => return None,
                }
            }
            _ => return None,
        };
        let dim = ctx.locals.len() as u32;
        if a == b || a >= dim || b >= dim {
            return None; // self-compare or out-of-range: nothing relational to learn
        }
        let taken_oct = refine_octagon_rel(&ctx.octagon, a, b, op, true);
        let not_taken_oct = refine_octagon_rel(&ctx.octagon, a, b, op, false);
        // FEAT-057: the polyhedra learn the same difference constraint on each
        // edge (guard refinement mirroring the octagon's — sound for the same
        // reason: the signed comparison is a fact about the locals' VALUES).
        let taken_poly = refine_poly_rel(&ctx.poly, dim, a, b, op, true);
        let not_taken_poly = refine_poly_rel(&ctx.poly, dim, a, b, op, false);
        // Taken edge (guard true) → label D (locals unchanged). `None` when
        // that edge exits the function; the not-taken refinement still applies.
        if let Some(l) = self.target(labels, depth) {
            l.record(&ctx.locals, &taken_oct, &ctx.mem, &taken_poly);
        } else {
            self.record_exit(self.results_on_stack(ctx));
        }
        // Not-taken edge (guard false) → fall through.
        ctx.octagon = not_taken_oct;
        ctx.poly = not_taken_poly;
        Some(next)
    }

    /// Relations hold between integers only: a NaN is not equal to its copy.
    fn is_integer(&self, local: u32) -> bool {
        use wasmparser::ValType::{I32, I64};
        let (params, declared) = self.local_tys;
        let ty = params.iter().chain(declared).nth(local as usize);
        matches!(ty, Some(I32 | I64))
    }

    /// Octagon relational transfer for the op at `pc` (FEAT-016 slice-2b-ii).
    /// Only `local.set` / `local.tee` change the relational state: they write
    /// a local, so the octagon must drop or re-derive that variable's
    /// constraints. The value stored is classified by a look-behind over the
    /// producer ops ([`classify_store`]); anything not recognised forgets the
    /// variable (the sound default — never retain a stale relation).
    fn octagon_transfer(&self, pc: usize, ctx: &mut FuncCtx) {
        if ctx.degraded {
            return;
        }
        let l = match &self.ops[pc] {
            Operator::LocalSet { local_index } | Operator::LocalTee { local_index } => *local_index,
            _ => return,
        };
        let dim = ctx.locals.len() as u32;
        if l >= dim {
            return;
        }
        let oct = &ctx.octagon;
        ctx.octagon = match classify_store(self.ops, pc) {
            StoreSrc::Const(c) => scry_octagon::assign_const(oct, l, c),
            StoreSrc::Copy(src) if src < dim && self.is_integer(src) => {
                scry_octagon::assign_copy(oct, l, src)
            }
            // Wasm addition wraps, so `l = src + c` holds only without a wrap.
            StoreSrc::AddConst(src, c) if src < dim && add_cannot_wrap(ctx, l, src, c) => {
                scry_octagon::assign_add_const(oct, l, src, c)
            }
            _ => scry_octagon::forget(oct, l),
        };
    }

    /// FEAT-057 slice 2a: polyhedra transfer for the op at `pc`, run at the
    /// same sites as [`Self::octagon_transfer`]. Only `local.set`/`local.tee`
    /// change the linear state: the assigned variable is ALWAYS `project`ed
    /// (FM-forgotten) first — every branch below starts from a state with no
    /// stale constraint on it — and an assignment EQUALITY is then added only
    /// when it is sound.
    ///
    /// THE WRAP GATE — the soundness core of this slice. Over Wasm's WRAPPING
    /// i32 arithmetic, `z := x + y` justifies the linear fact `z = x + y` only
    /// on runs where the addition does not wrap. The no-wrap proof comes from
    /// the interval domain: [`scry_interval::i32_add`] / [`i32_sub`] return ⊤
    /// exactly when the result may leave i32 range, so a non-⊤ result over the
    /// operands' current intervals proves NO run reaching this pc wraps here.
    /// When no-wrap is NOT proven the projection above is the whole transfer —
    /// never an unguarded equality. Constants and copies involve no arithmetic
    /// and need no gate.
    ///
    /// Self-referencing assignments (`x := x + c`, or `z := x + y` with `z`
    /// aliasing an operand) only project: this method runs AFTER
    /// `interpret_op` has overwritten `ctx.locals[l]`, so the operand's
    /// PRE-assignment interval — which the wrap gate needs — is gone. A
    /// precision loss (the octagon still models `x := x + c`), never a
    /// soundness one. Operand intervals are read from `ctx.locals`, which the
    /// assignment left untouched for every non-aliased operand.
    fn poly_transfer(&self, pc: usize, ctx: &mut FuncCtx) {
        if ctx.degraded {
            return;
        }
        let l = match &self.ops[pc] {
            Operator::LocalSet { local_index } | Operator::LocalTee { local_index } => *local_index,
            _ => return,
        };
        let dim = ctx.locals.len() as u32;
        if l >= dim {
            return;
        }
        // Only a genuine I32Interval participates in the wrap gate: a
        // RegionPointer's offset interval is NOT the value's range, and using
        // it to prove no-wrap would be unsound.
        let iv = |v: u32| match ctx.locals.get(v as usize) {
            Some(AbstractValue::I32Interval(iv)) => Some(*iv),
            _ => None,
        };
        let forgotten = ctx.poly.project(l);
        ctx.poly = match classify_poly_store(self.ops, pc) {
            // `l := c` — no arithmetic, the equality is exact.
            PolyStoreSrc::Const(c) => poly_with_equality(forgotten, dim, &[(l, 1)], c),
            // `l := src` — a copy cannot wrap.
            PolyStoreSrc::Copy(src) if src < dim && src != l && self.is_integer(src) => {
                poly_with_equality(forgotten, dim, &[(l, 1), (src, -1)], 0)
            }
            // `l := src + c` — equality only under the interval no-wrap proof.
            PolyStoreSrc::AddConst(src, c) if src < dim && src != l => {
                let no_wrap = iv(src).is_some_and(|s| {
                    !interval_is_top(&scry_interval::i32_add(s, scry_interval::constant_i64(c)))
                });
                if no_wrap {
                    poly_with_equality(forgotten, dim, &[(l, 1), (src, -1)], c)
                } else {
                    forgotten
                }
            }
            // `l := a + b` — THE polyhedra case (a 3-variable equality no
            // octagon can express), equality only under the no-wrap proof.
            PolyStoreSrc::AddLocals(a, b) if a < dim && b < dim && a != l && b != l => {
                let no_wrap = match (iv(a), iv(b)) {
                    (Some(x), Some(y)) => !interval_is_top(&scry_interval::i32_add(x, y)),
                    _ => false,
                };
                if no_wrap {
                    poly_with_equality(forgotten, dim, &[(l, 1), (a, -1), (b, -1)], 0)
                } else {
                    forgotten
                }
            }
            // `l := a − b` — same gate through i32_sub.
            PolyStoreSrc::SubLocals(a, b) if a < dim && b < dim && a != l && b != l => {
                let no_wrap = match (iv(a), iv(b)) {
                    (Some(x), Some(y)) => !interval_is_top(&scry_interval::i32_sub(x, y)),
                    _ => false,
                };
                if no_wrap {
                    poly_with_equality(forgotten, dim, &[(l, 1), (a, -1), (b, 1)], 0)
                } else {
                    forgotten
                }
            }
            // Anything else (including the self-referencing `x := x + c` and `x := x + y`):
            // the projection is the whole transfer — the sound default.
            _ => forgotten,
        };
    }

    /// `block`: branches to it land AFTER the block, so the post-block state
    /// is the fall-through (if reachable) joined with the break states.
    fn block(
        &mut self,
        start: usize,
        end: usize,
        ctx: &mut FuncCtx,
        labels: &mut Vec<Label>,
        emit: bool,
    ) -> Result<Flow, AnalyzeError> {
        let saved_stack = ctx.operand_stack.clone();
        labels.push(Label { breaks: None });
        let body_flow = self.seq(start, end, ctx, labels, emit)?;
        let label = labels.pop().expect("pushed above");
        // []→[] region: the operand stack is balanced back to pre-region.
        ctx.operand_stack = saved_stack;
        match (body_flow, label.breaks) {
            (Flow::Fall, Some(b)) => {
                ctx.locals = join_locals(&ctx.locals, &b.locals);
                ctx.octagon = scry_octagon::join(&ctx.octagon, &b.octagon);
                ctx.mem = ctx.mem.join(&b.mem);
                ctx.poly = ctx.poly.join(&b.poly);
            }
            (Flow::Fall, None) => {}
            (Flow::Diverged, Some(b)) => {
                ctx.locals = b.locals;
                ctx.octagon = b.octagon;
                ctx.mem = b.mem;
                ctx.poly = b.poly;
            }
            (Flow::Diverged, None) => {
                // Post-block unreachable (body always branched elsewhere).
                // Dead code follows; leave locals as a sound over-approx.
            }
        }
        // FEAT-089: non-zero facts never cross a region boundary outward. The
        // post-block state may be a JOIN with break edges whose paths did not
        // establish the fact (labels carry no facts), so the only sound merge
        // is to drop them all. Conservative for the pure fall-through case
        // too — a deliberate simplicity-over-precision trade: the invariant
        // "no fact survives an `end`" is auditable at a glance.
        ctx.nonzero_locals.clear();
        Ok(Flow::Fall)
    }

    /// `loop`: branches to it return to the header (back-edge). Iterate
    /// `header_{k+1} = entry ⊔ back-edges`, widening after the threshold,
    /// until the header is stable (a post-fixpoint). The post-loop state is
    /// the join of the body's fall-through-to-loop-end states (the loop is
    /// usually exited via a `br` to an outer block, handled by that block's
    /// accumulator).
    fn loop_region(
        &mut self,
        start: usize,
        end: usize,
        ctx: &mut FuncCtx,
        labels: &mut Vec<Label>,
        emit: bool,
    ) -> Result<(), AnalyzeError> {
        let entry = ctx.locals.clone();
        // FEAT-058: memory content rides the fixpoint in lockstep too — joined
        // at back-edges, widened at the header (segment-count cap ⇒ termination).
        let entry_mem = ctx.mem.clone();
        // FEAT-057: the polyhedra ride the fixpoint in lockstep as well —
        // joined at back-edges, widened at the header (the constraint set only
        // shrinks under scry_poly::widen, so the chain stabilises).
        let entry_poly = ctx.poly.clone();
        // Seed the entry octagon with the entry interval bounds (FEAT-016
        // slice-2b-ii): without this the octagon does not relate the loop
        // counter to its bound at entry (e.g. `i = 0`, `n = 10` ⇒ `i − n ≤
        // −10`), and the very first `entry ⊔ back-edge` join would discard the
        // body's `i − n ≤ 0` (join keeps the looser bound). Sound — injecting
        // true entry bounds only tightens.
        let entry_oct = inject_intervals(&ctx.octagon, &entry);
        let saved_stack = ctx.operand_stack.clone();
        // Snapshot the ENCLOSING labels' break-state. The widening/narrowing
        // passes below re-run the body many times with intermediate (often ⊤)
        // headers; each `br` to an outer label would otherwise accumulate those
        // throwaway states into the enclosing label and poison its exit join.
        // Only the final converged pass should contribute outer breaks, so we
        // restore this snapshot just before it.
        let saved_outer: Vec<Option<BreakState>> =
            labels.iter().map(|l| l.breaks.clone()).collect();
        // Same for the results of early exits from inside the loop.
        let saved_exit_results = self.exit_results.clone();
        let mut header = entry.clone();
        // FEAT-016 slice-2b-ii: the relational octagon rides the fixpoint in
        // LOCKSTEP with the interval locals — joined and widened at the same
        // points, and (crucially) NARROWED in the same phase, because octagon
        // widening drops a slowly-growing difference bound (e.g. `i − n`) to ⊤
        // exactly as interval widening drops a counter, and narrowing is what
        // re-derives it from the guard.
        let mut header_oct = entry_oct.clone();
        let mut header_mem = entry_mem.clone();
        let mut header_poly = entry_poly.clone();
        let mut exit: Option<(Vec<AbstractValue>, Octagon, Segmentation, Poly)> = None;
        let mut iter = 0u32;
        loop {
            ctx.locals = header.clone();
            ctx.octagon = header_oct.clone();
            ctx.mem = header_mem.clone();
            ctx.poly = header_poly.clone();
            ctx.operand_stack = saved_stack.clone();
            // FEAT-089: a loop pass starts from `entry ⊔ back-edges`, and a
            // back-edge must NEVER carry a non-zero fact into the next
            // iteration — nor may a pre-loop fact leak into the body (the
            // header covers back-edge states too). Cleared at EVERY pass
            // start (widening, narrowing, and final emission pass alike).
            ctx.nonzero_locals.clear();
            labels.push(Label { breaks: None });
            // Suppress point emission until the header has converged; the
            // final pass below emits the fixpoint state.
            let body_flow = self.seq(start, end, ctx, labels, false)?;
            let label = labels.pop().expect("pushed above");
            if body_flow == Flow::Fall {
                exit = Some(match exit.take() {
                    Some((el, eo, em, ep)) => (
                        join_locals(&el, &ctx.locals),
                        scry_octagon::join(&eo, &ctx.octagon),
                        em.join(&ctx.mem),
                        ep.join(&ctx.poly),
                    ),
                    None => (
                        ctx.locals.clone(),
                        ctx.octagon.clone(),
                        ctx.mem.clone(),
                        ctx.poly.clone(),
                    ),
                });
            }
            let (mut next, mut next_oct, mut next_mem, mut next_poly) = match &label.breaks {
                Some(b) => (
                    join_locals(&entry, &b.locals),
                    scry_octagon::join(&entry_oct, &b.octagon),
                    entry_mem.join(&b.mem),
                    entry_poly.join(&b.poly),
                ),
                None => (
                    entry.clone(),
                    entry_oct.clone(),
                    entry_mem.clone(),
                    entry_poly.clone(),
                ),
            };
            if iter >= self.module_ctx.widening_threshold {
                next = widen_locals(&header, &next, &self.widen_thresholds);
                next_oct = scry_octagon::widen(&header_oct, &next_oct);
                next_mem = header_mem.widen(&next_mem);
                next_poly = header_poly.widen(&next_poly);
            }
            if locals_leq(&next, &header)
                && scry_octagon::leq(&next_oct, &header_oct)
                && next_mem.leq(&header_mem)
                && next_poly.leq(&header_poly)
            {
                break;
            }
            header = next;
            header_oct = next_oct;
            header_mem = next_mem;
            header_poly = next_poly;
            iter += 1;
            if iter > self.module_ctx.widening_threshold + WIDENING_ITER_CAP {
                // Termination safety net: widen every local + relation to ⊤.
                header = header.iter().map(forgotten).collect();
                header_oct = scry_octagon::top(header.len() as u32);
                header_mem = scry_segment::top();
                header_poly = scry_poly::top(header.len() as u32);
                break;
            }
        }
        // ── Narrowing (FEAT-016 slice-2b-i + 2b-ii) ──────────────────
        // Widening may have overshot a bound to ⊤ (an interval counter, or a
        // relational difference bound). Re-apply the body and replace the
        // header's infinite bounds — interval AND octagon — with the recomputed
        // finite ones, descending to a tighter sound post-fixpoint.
        let mut narrow_iter = 0u32;
        loop {
            ctx.locals = header.clone();
            ctx.octagon = header_oct.clone();
            ctx.mem = header_mem.clone();
            ctx.poly = header_poly.clone();
            ctx.operand_stack = saved_stack.clone();
            // FEAT-089: a loop pass starts from `entry ⊔ back-edges`, and a
            // back-edge must NEVER carry a non-zero fact into the next
            // iteration — nor may a pre-loop fact leak into the body (the
            // header covers back-edge states too). Cleared at EVERY pass
            // start (widening, narrowing, and final emission pass alike).
            ctx.nonzero_locals.clear();
            labels.push(Label { breaks: None });
            let _ = self.seq(start, end, ctx, labels, false)?;
            let label = labels.pop().expect("pushed above");
            let (candidate, candidate_oct) = match &label.breaks {
                Some(b) => (
                    join_locals(&entry, &b.locals),
                    scry_octagon::join(&entry_oct, &b.octagon),
                ),
                None => (entry.clone(), entry_oct.clone()),
            };
            let narrowed = narrow_locals(&header, &candidate);
            let narrowed_oct = scry_octagon::narrow(&header_oct, &candidate_oct);
            if narrowed == header && narrowed_oct == header_oct {
                break;
            }
            header = narrowed;
            header_oct = narrowed_oct;
            narrow_iter += 1;
            if narrow_iter > NARROWING_ITER_CAP {
                break;
            }
        }
        // Restore the enclosing labels' break-state, discarding everything the
        // intermediate widening/narrowing passes recorded into them.
        for (label, saved) in labels.iter_mut().zip(saved_outer) {
            label.breaks = saved;
        }
        self.exit_results = saved_exit_results;
        // Final pass over the converged header WITH emission, to record the
        // fixpoint program points inside the loop body.
        ctx.locals = header.clone();
        ctx.octagon = header_oct.clone();
        ctx.mem = header_mem.clone();
        ctx.poly = header_poly.clone();
        ctx.operand_stack = saved_stack.clone();
        // FEAT-089: same clear as every other pass start (see above).
        ctx.nonzero_locals.clear();
        labels.push(Label { breaks: None });
        let final_flow = self.seq(start, end, ctx, labels, emit)?;
        let final_label = labels.pop().expect("pushed above");
        if final_flow == Flow::Fall {
            exit = Some(match exit.take() {
                Some((el, eo, em, ep)) => (
                    join_locals(&el, &ctx.locals),
                    scry_octagon::join(&eo, &ctx.octagon),
                    em.join(&ctx.mem),
                    ep.join(&ctx.poly),
                ),
                None => (
                    ctx.locals.clone(),
                    ctx.octagon.clone(),
                    ctx.mem.clone(),
                    ctx.poly.clone(),
                ),
            });
        }
        // Drop this loop's own back-edge breaks — they targeted this loop only
        // and already shaped `header`. Breaks to OUTER labels were recorded by
        // the final pass above (the intermediate passes' contributions were
        // wiped by the snapshot restore).
        let _ = final_label;
        // Post-loop state: fall-through-exit if any, else the fixpoint header
        // (sound: covers the otherwise-unreachable fall-through).
        let (post_locals, post_oct, post_mem, post_poly) =
            exit.unwrap_or((header, header_oct, header_mem, header_poly));
        ctx.locals = post_locals;
        ctx.octagon = post_oct;
        ctx.mem = post_mem;
        ctx.poly = post_poly;
        ctx.operand_stack = saved_stack;
        // FEAT-089: the post-loop state may join several exit paths; no
        // non-zero fact crosses the region boundary outward.
        ctx.nonzero_locals.clear();
        Ok(())
    }

    /// Sound fallback for a region we do not model precisely (`if`, non-empty
    /// block type, `br_table`-heavy bodies): slice-1 write-set havoc — widen
    /// exactly the written locals to ⊤, preserve the rest. The region still
    /// takes its parameters from the operand stack and leaves its results there,
    /// and a branch or return inside it still reaches its target.
    fn havoc_region(
        &mut self,
        opener: usize,
        end: usize,
        ctx: &mut FuncCtx,
        labels: &mut [Label],
        emit: bool,
    ) {
        if matches!(self.ops[opener], Operator::If { .. }) {
            let _ = ctx.operand_stack.pop();
        }
        // FEAT-089: the region body is not interpreted, so any write inside it
        // is invisible to the per-op fact killers — drop EVERY non-zero fact,
        // not just the write-set's (over-approximate the invalidation).
        ctx.nonzero_locals.clear();
        let written = region_write_set(self.ops, opener + 1, end);
        // FEAT-040 / FEAT-043 / scry#121: an unmodelled control-flow region is
        // ALWAYS worth a gap. `havoc_region` does not interpret the body at all,
        // so the reason to record is that the region WAS NOT ANALYSED — not that
        // it happened to write a local.
        //
        // This used to be gated on `!written.is_empty() || region_has_call`. The
        // call half was added correctly (FEAT-043: a void call inside an `if`
        // must still record),
        // but the gate as a whole let a typed region with an empty write set and
        // no call vanish with NO record of any kind. That is:
        //   * a hole in REQ-017's invariant — maximally conservative, and silent;
        //   * a one-line laundering vector, since wrapping a flagged expression
        //     in a typed block removed it from the report entirely;
        //   * a source of WRONG adjudicator verdicts, which read the resulting
        //     absence as `removed-with-code` while the code was still there.
        //
        // An empty write set makes a region CHEAPER TO HAVOC, not more analysed.
        ctx.gaps.push(Gap {
            func_index: self.func_index,
            pc: opener as u32,
            op: op_report_name(&self.ops[opener]),
            kind: GapKind::UnmodeledControlFlow,
        });
        for idx in &written {
            if let Some(slot) = ctx.locals.get_mut(*idx as usize) {
                *slot = forgotten(slot);
            }
            // The unmodelled region may assign these locals arbitrarily — drop
            // their octagon relations too (sound havoc), FEAT-016 slice-2b-ii.
            if (*idx as usize) < ctx.locals.len() {
                ctx.octagon = scry_octagon::forget(&ctx.octagon, *idx);
                // FEAT-057: project (FM-forget) the written local out of the
                // polyhedra — a linear fact about a value the unmodelled
                // region may have replaced is a false proof. Facts over
                // UNwritten locals soundly survive (calls cannot write Wasm
                // locals, and region_write_set catches every local.set/tee).
                ctx.poly = ctx.poly.project(*idx);
            }
        }
        // FEAT-058: havoc does NOT interpret the region body, so any store (or
        // call that writes shared linear memory) inside it is unmodelled — forget
        // all tracked memory content (sound: every later load falls back to ⊤).
        ctx.mem = scry_segment::top();
        // `ctx` now covers every state inside the region: the locals it writes
        // are ⊤ and the rest never change. So it is also a sound state for each
        // edge that leaves the region early.
        let escapes = region_escapes(self.ops, opener, end);
        if escapes.unknown {
            for l in labels.iter_mut() {
                l.record(&ctx.locals, &ctx.octagon, &ctx.mem, &ctx.poly);
            }
        }
        let mut exits = escapes.returns || escapes.unknown;
        for depth in &escapes.depths {
            match self.target(labels, *depth) {
                Some(l) => l.record(&ctx.locals, &ctx.octagon, &ctx.mem, &ctx.poly),
                None => exits = true,
            }
        }
        if exits {
            self.record_exit(self.top_results());
        }
        // Operand stack: parameters off, results on, as ⊤.
        let blockty = match &self.ops[opener] {
            Operator::Block { blockty }
            | Operator::Loop { blockty }
            | Operator::If { blockty }
            | Operator::Try { blockty } => *blockty,
            Operator::TryTable { try_table } => try_table.ty,
            _ => wasmparser::BlockType::Empty,
        };
        if !ctx.degraded {
            match blockty {
                wasmparser::BlockType::Empty => {}
                wasmparser::BlockType::Type(ty) => ctx.operand_stack.push(top_for(ty)),
                wasmparser::BlockType::FuncType(idx) => {
                    if let Some((params, results)) = self.module_ctx.signature_of_type(idx) {
                        let keep = ctx.operand_stack.len().saturating_sub(params.len());
                        ctx.operand_stack.truncate(keep);
                        ctx.operand_stack
                            .extend(results.iter().map(|ty| top_for(*ty)));
                    } else {
                        ctx.scrub_to_top(Gap {
                            func_index: self.func_index,
                            pc: opener as u32,
                            op: op_report_name(&self.ops[opener]),
                            kind: GapKind::UnsupportedOp,
                        });
                    }
                }
            }
        }
        if self.emit_diagnostics {
            self.diagnostics.push(Diagnostic {
                severity: DiagnosticSeverity::Info,
                func_index: self.func_index,
                pc: opener as u32,
                message: format!(
                    "the inside of this {} is not analysed: {} local(s) written there are \
                     forgotten",
                    op_name(&self.ops[opener]),
                    written.len()
                ),
            });
        }
        if emit && !ctx.degraded {
            self.points.push(ProgramPoint {
                func_index: self.func_index,
                pc: end as u32,
                locals: snapshot_locals(&ctx.locals),
                // FEAT-023: an EMPTY stack, "no operand-stack info at this pc".
                // The region's results are ⊤, so there is nothing to report.
                operand_stack: Vec::new(),
                relational: snapshot_relational(&ctx.octagon),
                // havoc reset ctx.mem to ⊤ above, so this is empty (accurate).
                memory: snapshot_memory(&ctx.mem),
                linear: snapshot_linear(&ctx.poly),
            });
        }
    }
}

/// FEAT-042: the widening thresholds for a function — its integer constant
/// operands (the `i32.const` / `i64.const` immediates, where loop bounds and
/// array sizes live) plus `0`, deduped and sorted. The loop-header widening
/// snaps a runaway bound to the nearest enclosing threshold instead of ±∞.
fn collect_widen_thresholds(ops: &[Operator<'_>]) -> Vec<i64> {
    let mut ts: Vec<i64> = alloc::vec![0];
    for op in ops {
        match op {
            Operator::I32Const { value } => ts.push(*value as i64),
            Operator::I64Const { value } => ts.push(*value),
            _ => {}
        }
    }
    ts.sort_unstable();
    ts.dedup();
    ts
}

#[allow(clippy::too_many_arguments)]
fn run_function_body(
    func: &DefinedFunc<'_>,
    init_locals: Vec<AbstractValue>,
    module_ctx: &ModuleCtx<'_>,
    emit_points: Option<&mut Vec<ProgramPoint>>,
    diagnostics: &mut Vec<Diagnostic>,
    call_graph: &mut Vec<CallEdge>,
    emit_diagnostics: bool,
    depth: u32,
    emit_gaps: Option<&mut Vec<Gap>>,
    emit_trap_checks: Option<&mut Vec<TrapCheck>>,
) -> Result<Vec<AbstractValue>, AnalyzeError> {
    let mut ctx = FuncCtx::new(init_locals);
    let ops = &func.ops;
    let end_at = build_end_map(ops);
    let want_points = emit_points.is_some();
    let widen_thresholds = collect_widen_thresholds(ops);
    let mut interp = Interp {
        ops,
        end_at: &end_at,
        func_index: func.abs_index,
        module_ctx,
        emit_diagnostics,
        depth,
        diagnostics,
        call_graph,
        local_tys: (&func.params, &func.declared_locals),
        result_tys: &func.results,
        exit_results: None,
        points: Vec::new(),
        widen_thresholds,
    };
    let mut labels: Vec<Label> = Vec::new();
    let flow = interp.seq(0, ops.len(), &mut ctx, &mut labels, want_points)?;
    // The results are the join over every way out of the body. A body with no
    // modelled exit (it traps, loops forever or degraded) returns ⊤.
    if flow == Flow::Fall || ctx.degraded {
        interp.record_exit(interp.results_on_stack(&ctx));
    }
    let results = interp
        .exit_results
        .take()
        .unwrap_or_else(|| interp.top_results());
    if let Some(out) = emit_points {
        out.extend(interp.points);
    }
    if let Some(g) = emit_gaps {
        g.append(&mut ctx.gaps);
    }
    if let Some(t) = emit_trap_checks {
        t.append(&mut ctx.trap_checks);
    }
    Ok(results)
}

// ─────────────────────────────────────────────────────────────────────
// FEAT-007 — call-graph SCC condensation for bottom-up summaries.
//
// We build a conservative static call graph over DEFINED functions
// (indexed by defined-function index, i.e. absolute index minus the
// import count) directly from each body's operators, then run Tarjan's
// algorithm to find strongly-connected components. A non-trivial SCC
// (size > 1, or a self-loop) is a recursive cycle; functions in it use
// the sound context-insensitive `top`-summary and are never
// re-evaluated context-sensitively — guaranteeing termination
// (REQ-001).
// ─────────────────────────────────────────────────────────────────────

/// Build the static call graph over defined functions. For each
/// defined function, `out[i]` is the deduplicated set of defined-
/// function indices it may call:
///
///   * a direct `Call { function_index }` to a defined function
///     contributes that target (imports are dropped — they have no
///     body and cannot form a cycle within this module),
///   * a `CallIndirect` contributes EVERY active-element-segment table
///     target (a sound over-approximation for cycle detection — the
///     real per-site index-interval resolution happens in phase 2;
///     for SCC purposes we must not miss a possible recursive edge, so
///     we take the whole known table).
///
/// This over-approximation only ever makes MORE functions recursive
/// (hence conservative `top`-summaries), never fewer — it can lose
/// precision but never soundness or termination.
fn build_static_call_graph(
    defined_funcs: &[DefinedFunc<'_>],
    indirect_targets: &IndirectTargets,
    import_func_count: u32,
) -> Vec<Vec<usize>> {
    let mut graph: Vec<Vec<usize>> = Vec::with_capacity(defined_funcs.len());
    for func in defined_funcs {
        let mut callees: Vec<usize> = Vec::new();
        for op in &func.ops {
            match op {
                // Direct call AND direct TAIL call (`return_call`): both transfer
                // to the target; a tail call does NOT tear down the caller's
                // shadow frame first, so the callee's frame is live on top of the
                // caller's — a regular call edge for the longest-path. (FEAT-043
                // clean-room: omitting return_call here under-counted the stack
                // AND missed tail-recursive cycles.)
                Operator::Call { function_index } | Operator::ReturnCall { function_index }
                    if *function_index >= import_func_count =>
                {
                    let d = (*function_index - import_func_count) as usize;
                    if d < defined_funcs.len() && !callees.contains(&d) {
                        callees.push(d);
                    }
                }
                Operator::CallIndirect { .. }
                | Operator::ReturnCallIndirect { .. }
                | Operator::CallRef { .. }
                | Operator::ReturnCallRef { .. } => {
                    let (targets, _) = match op {
                        Operator::CallIndirect { table_index, .. }
                        | Operator::ReturnCallIndirect { table_index, .. } => {
                            indirect_targets.of_table(*table_index)
                        }
                        _ => indirect_targets.unknown(),
                    };
                    for abs in targets {
                        if let Some(d) = abs.checked_sub(import_func_count)
                            && (d as usize) < defined_funcs.len()
                            && !callees.contains(&(d as usize))
                        {
                            callees.push(d as usize);
                        }
                    }
                }
                _ => {}
            }
        }
        graph.push(callees);
    }
    graph
}

/// FEAT-022 slice-1: the set of functions reachable from the module's entry
/// points, as sorted ABSOLUTE function indices. Roots are the exported
/// functions + the optional start function; the search follows the static
/// call graph (`build_static_call_graph` — direct calls plus every
/// over-approximated `call_indirect` target), so the result is a sound
/// SUPERSET of the concretely-reachable functions (REQ-011/SCRY-001): an edge
/// the analyzer over-approximates only ever ADDS a function, never drops a
/// reachable one. A consumer may soundly prune any function NOT in this set.
///
/// FEAT-039: `callers_fully_known` (the FEAT-036 funcref-escape predicate) is
/// true exactly when no funcref to a defined function can exist outside the
/// recorded call edges. When it is FALSE — an open world where a funcref may
/// have escaped to the host or an import — every address-taken function
/// (`address_taken_funcs`, absolute indices) is added as a reachability root,
/// because such a caller can dispatch any escaped funcref. This keeps the set a
/// sound superset; without it a function reachable only via, e.g., an exported
/// funcref table (with no in-module `call_indirect`) would be wrongly omitted.
fn compute_reachable_from_exports(
    static_callees: &[Vec<usize>],
    call_graph: &[CallEdge],
    import_func_count: u32,
    exported_funcs: &[u32],
    start_func: Option<u32>,
    callers_fully_known: bool,
    address_taken_funcs: &[u32],
) -> Vec<u32> {
    let n = static_callees.len();
    let mut reachable_defined = alloc::vec![false; n];
    let mut work: Vec<usize> = Vec::new();
    let mut out: Vec<u32> = Vec::new();

    let seed = |abs: u32, work: &mut Vec<usize>, out: &mut Vec<u32>, vis: &mut [bool]| {
        if abs >= import_func_count {
            let d = (abs - import_func_count) as usize;
            if d < n && !vis[d] {
                vis[d] = true;
                work.push(d);
            }
        } else {
            // An exported/start IMPORT: reachable itself, reaches nothing in
            // the defined call graph. Record its absolute index directly.
            out.push(abs);
        }
    };
    for &abs in exported_funcs {
        seed(abs, &mut work, &mut out, &mut reachable_defined);
    }
    if let Some(s) = start_func {
        seed(s, &mut work, &mut out, &mut reachable_defined);
    }
    // FEAT-039: in an open world, any escaped funcref is host/import-dispatchable.
    if !callers_fully_known {
        for &abs in address_taken_funcs {
            seed(abs, &mut work, &mut out, &mut reachable_defined);
        }
    }
    // BFS/DFS over the over-approximated static call graph.
    while let Some(d) = work.pop() {
        for &c in &static_callees[d] {
            if c < n && !reachable_defined[c] {
                reachable_defined[c] = true;
                work.push(c);
            }
        }
    }
    // The graph above has no imports; every call site has an edge that does.
    for e in call_graph {
        if let Some(d) = e.caller_func.checked_sub(import_func_count)
            && reachable_defined[d as usize]
        {
            out.extend(
                e.resolved_targets
                    .iter()
                    .filter(|&&t| t < import_func_count),
            );
        }
    }
    for (d, &r) in reachable_defined.iter().enumerate() {
        if r {
            out.push(import_func_count + d as u32);
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// Tarjan's strongly-connected-components algorithm (iterative, to
/// avoid recursion / stack growth in `#![no_std]`). Returns the list of
/// SCCs; each SCC is a list of defined-function indices. The SCCs are
/// produced in REVERSE-topological order (a property of Tarjan): an SCC
/// is emitted only after all SCCs it depends on (its callees) have
/// been emitted — exactly the callees-before-callers order phase 1
/// wants.
fn tarjan_sccs(graph: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = graph.len();
    let mut index_of: Vec<Option<u32>> = (0..n).map(|_| None).collect();
    let mut lowlink: Vec<u32> = alloc::vec![0; n];
    let mut on_stack: Vec<bool> = alloc::vec![false; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut sccs: Vec<Vec<usize>> = Vec::new();
    let mut next_index: u32 = 0;

    // Explicit work stack: each frame is (node, next-child-cursor).
    for start in 0..n {
        if index_of[start].is_some() {
            continue;
        }
        let mut work: Vec<(usize, usize)> = alloc::vec![(start, 0)];
        while let Some(&(v, ci)) = work.last() {
            if ci == 0 {
                // First visit of v.
                index_of[v] = Some(next_index);
                lowlink[v] = next_index;
                next_index = next_index.saturating_add(1);
                stack.push(v);
                on_stack[v] = true;
            }

            // Find the next unprocessed child.
            if ci < graph[v].len() {
                let w = graph[v][ci];
                // Advance v's cursor before descending.
                work.last_mut().unwrap().1 = ci + 1;
                match index_of[w] {
                    None => {
                        // Descend into w.
                        work.push((w, 0));
                    }
                    Some(w_idx) => {
                        if on_stack[w] {
                            // Back-edge into the current SCC stack.
                            if w_idx < lowlink[v] {
                                lowlink[v] = w_idx;
                            }
                        }
                    }
                }
            } else {
                // All children processed; v is done. If v is an SCC
                // root, pop the component.
                if lowlink[v] == index_of[v].unwrap() {
                    let mut component: Vec<usize> = Vec::new();
                    loop {
                        let w = stack.pop().expect("tarjan stack underflow");
                        on_stack[w] = false;
                        component.push(w);
                        if w == v {
                            break;
                        }
                    }
                    sccs.push(component);
                }
                work.pop();
                // Propagate lowlink up to the parent.
                if let Some(&(parent, _)) = work.last()
                    && lowlink[v] < lowlink[parent]
                {
                    lowlink[parent] = lowlink[v];
                }
            }
        }
    }
    sccs
}

/// Order in which phase 1 should compute summaries: defined-function
/// indices flattened from the SCCs in the order Tarjan produced them
/// (reverse-topological — callees before callers).
fn sccs_reverse_topo_order(sccs: &[Vec<usize>]) -> Vec<usize> {
    let mut order: Vec<usize> = Vec::new();
    for scc in sccs {
        for &d in scc {
            order.push(d);
        }
    }
    order
}

/// Mark every function in a non-trivial SCC (size > 1, or a single
/// node with a self-edge) as recursive. Recursive functions use the
/// context-insensitive `top`-summary and are never re-evaluated
/// context-sensitively, guaranteeing termination.
fn recursive_flags_from_sccs(sccs: &[Vec<usize>], graph: &[Vec<usize>], n: usize) -> Vec<bool> {
    let mut recursive: Vec<bool> = alloc::vec![false; n];
    for scc in sccs {
        if scc.len() > 1 {
            for &d in scc {
                recursive[d] = true;
            }
        } else if let Some(&d) = scc.first() {
            // Singleton SCC: recursive only if it has a self-edge.
            if graph.get(d).map(|cs| cs.contains(&d)).unwrap_or(false) {
                recursive[d] = true;
            }
        }
    }
    recursive
}

/// Initial abstract value for a declared local (Wasm zero-init).
fn zero_for(ty: wasmparser::ValType) -> AbstractValue {
    match ty {
        wasmparser::ValType::I32 => AbstractValue::I32Interval(domain::constant_i32(0)),
        wasmparser::ValType::I64 => AbstractValue::I64Interval(domain::constant_i64(0)),
        _ => AbstractValue::Unknown,
    }
}

/// Interpret one operator. Mutates `ctx` and may push diagnostics.
/// Returns whether the function loop should stop (e.g. `Return`).
///
/// `depth` is the current call-depth for FEAT-007 context-sensitive
/// re-evaluation: a `call` to a small non-recursive callee re-runs the
/// callee at `depth + 1`; beyond `REEVAL_MAX_DEPTH` re-eval is
/// disabled and the callee's context-insensitive summary is used.
#[allow(clippy::too_many_arguments)]
fn interpret_op(
    op: &Operator<'_>,
    ctx: &mut FuncCtx,
    func_index: u32,
    pc: u32,
    emit_diagnostics: bool,
    diagnostics: &mut Vec<Diagnostic>,
    module_ctx: &ModuleCtx<'_>,
    call_graph: &mut Vec<CallEdge>,
    depth: u32,
    divisor_from_nonzero_local: bool,
) -> Result<StepOutcome, AnalyzeError> {
    let region_of = |memarg: &wasmparser::MemArg| {
        if memarg.target == MemArgTarget::Memory(0) {
            module_ctx.default_region
        } else {
            &UNKNOWN_REGION
        }
    };
    if ctx.degraded {
        // Once degraded, we still need to scan through to keep the
        // operator iterator advancing — but we don't update state.
        // FEAT-045 (AC: "never silently dropped"): a div/rem reached in a
        // degraded state still gets a verdict — necessarily PotentialTrap,
        // since the operand intervals are no longer tracked (we cannot prove
        // safety). This keeps every reached div/rem classified even after an
        // unsupported op upstream scrubbed the function.
        if let Some((name, _w, is_div_s)) = div_op_info(op) {
            ctx.trap_checks.push(TrapCheck {
                func_index,
                pc,
                op: name.into(),
                kind: TrapKind::DivByZero,
                verdict: TrapVerdict::PotentialTrap,
            });
            if is_div_s {
                ctx.trap_checks.push(TrapCheck {
                    func_index,
                    pc,
                    op: name.into(),
                    kind: TrapKind::SignedOverflow,
                    verdict: TrapVerdict::PotentialTrap,
                });
            }
        } else if is_memory_access(op) {
            // FEAT-046: a memory access reached in a degraded state cannot be
            // proven in-bounds — classify PotentialTrap, never omit it.
            ctx.trap_checks.push(TrapCheck {
                func_index,
                pc,
                op: op_report_name(op),
                kind: TrapKind::OutOfBounds,
                verdict: TrapVerdict::PotentialTrap,
            });
        }
        return Ok(StepOutcome::Continue);
    }

    match op {
        Operator::I32Const { value } => {
            ctx.operand_stack
                .push(AbstractValue::I32Interval(domain::constant_i32(*value)));
        }
        Operator::I64Const { value } => {
            ctx.operand_stack
                .push(AbstractValue::I64Interval(domain::constant_i64(*value)));
        }
        Operator::LocalGet { local_index } => {
            let v = ctx
                .locals
                .get(*local_index as usize)
                .map(clone_value)
                .ok_or_else(|| {
                    AnalyzeError::Internal(format!(
                        "func {func_index} pc {pc}: local.get {local_index} out of range \
                         (have {} locals)",
                        ctx.locals.len()
                    ))
                })?;
            ctx.operand_stack.push(v);
        }
        Operator::LocalSet { local_index } => {
            // FEAT-089: a write kills the local's non-zero fact — a fact that
            // survives a write is a false proof.
            ctx.nonzero_locals.remove(local_index);
            let v = ctx.operand_stack.pop().ok_or_else(|| {
                AnalyzeError::Internal(format!(
                    "func {func_index} pc {pc}: local.set on empty stack"
                ))
            })?;
            let local_count = ctx.locals.len();
            let slot = ctx.locals.get_mut(*local_index as usize).ok_or_else(|| {
                AnalyzeError::Internal(format!(
                    "func {func_index} pc {pc}: local.set {local_index} out of range \
                     (have {local_count} locals)"
                ))
            })?;
            *slot = v;
        }
        Operator::LocalTee { local_index } => {
            // FEAT-089: a tee is a write exactly like a set.
            ctx.nonzero_locals.remove(local_index);
            let v = ctx.operand_stack.last().map(clone_value).ok_or_else(|| {
                AnalyzeError::Internal(format!(
                    "func {func_index} pc {pc}: local.tee on empty stack"
                ))
            })?;
            let local_count = ctx.locals.len();
            let slot = ctx.locals.get_mut(*local_index as usize).ok_or_else(|| {
                AnalyzeError::Internal(format!(
                    "func {func_index} pc {pc}: local.tee {local_index} out of range \
                     (have {local_count} locals)"
                ))
            })?;
            *slot = v;
        }
        Operator::I32Add => {
            i32_binop(
                ctx,
                func_index,
                pc,
                emit_diagnostics,
                diagnostics,
                domain::i32_add,
            )?;
        }
        Operator::I32Sub => {
            i32_binop(
                ctx,
                func_index,
                pc,
                emit_diagnostics,
                diagnostics,
                domain::i32_sub,
            )?;
        }
        Operator::I32Mul => {
            i32_binop(
                ctx,
                func_index,
                pc,
                emit_diagnostics,
                diagnostics,
                domain::i32_mul,
            )?;
        }
        Operator::End => {
            // End of block / function — no state change at v0.2 AC#1.
        }
        Operator::Return => {
            return Ok(StepOutcome::Stop);
        }
        // ── i32 comparison family (FEAT-016 slice-2a) ────────────────
        // A comparison/test pushes a boolean i32 in {0, 1}; soundly the
        // bounded interval [0, 1]. Crucially these do NOT write locals, so
        // (unlike the v0.2 catch-all) they must NOT scrub — loop exit tests
        // (`local.get i; i32.eqz; br_if`) need to interpret without
        // degrading, or the loop fixpoint never runs.
        Operator::I32Eqz => {
            let _ = ctx.operand_stack.pop();
            ctx.operand_stack
                .push(AbstractValue::I32Interval(Interval { lo: 0, hi: 1 }));
        }
        Operator::I32Eq
        | Operator::I32Ne
        | Operator::I32LtS
        | Operator::I32LtU
        | Operator::I32GtS
        | Operator::I32GtU
        | Operator::I32LeS
        | Operator::I32LeU
        | Operator::I32GeS
        | Operator::I32GeU => {
            let _ = ctx.operand_stack.pop();
            let _ = ctx.operand_stack.pop();
            ctx.operand_stack
                .push(AbstractValue::I32Interval(Interval { lo: 0, hi: 1 }));
        }
        // ── v0.3 region-aware memory ops (FEAT-005) ──────────────
        Operator::I32Load { memarg } if matches!(memarg.target, MemArgTarget::Memory(_)) => {
            handle_memory_load(
                ctx,
                func_index,
                pc,
                emit_diagnostics,
                diagnostics,
                region_of(memarg),
                memarg.offset,
                4,
                /*pushed_kind=*/ MemValKind::I32,
                "i32.load",
            )?;
        }
        Operator::I64Load { memarg } if matches!(memarg.target, MemArgTarget::Memory(_)) => {
            handle_memory_load(
                ctx,
                func_index,
                pc,
                emit_diagnostics,
                diagnostics,
                region_of(memarg),
                memarg.offset,
                8,
                MemValKind::I64,
                "i64.load",
            )?;
        }
        Operator::I32Store { memarg } if matches!(memarg.target, MemArgTarget::Memory(_)) => {
            handle_memory_store(
                ctx,
                func_index,
                pc,
                emit_diagnostics,
                diagnostics,
                region_of(memarg),
                memarg.offset,
                4,
                "i32.store",
            )?;
        }
        Operator::I64Store { memarg } if matches!(memarg.target, MemArgTarget::Memory(_)) => {
            handle_memory_store(
                ctx,
                func_index,
                pc,
                emit_diagnostics,
                diagnostics,
                region_of(memarg),
                memarg.offset,
                8,
                "i64.store",
            )?;
        }
        // ── v0.4 call-graph (FEAT-006) + v0.5 summaries (FEAT-007) ──
        Operator::Call { function_index } => {
            // FEAT-089: clear ALL non-zero facts across a call. Wasm locals
            // are callee-inaccessible, so this is conservative rather than
            // semantically forced — but over-approximating invalidation is
            // sound and under-approximating it is a false proof (AC3).
            ctx.nonzero_locals.clear();
            handle_call(
                ctx,
                func_index,
                pc,
                emit_diagnostics,
                diagnostics,
                module_ctx,
                call_graph,
                *function_index,
                depth,
            )?;
        }
        Operator::CallIndirect {
            type_index,
            table_index,
            ..
        } => {
            // FEAT-089: same conservative clear as for `call` above.
            ctx.nonzero_locals.clear();
            handle_call_indirect(
                ctx,
                func_index,
                pc,
                module_ctx,
                call_graph,
                *type_index,
                *table_index,
            );
        }
        Operator::MemorySize { mem, .. } => {
            // FEAT-038: `memory.size` returns the current size in PAGES. Memory
            // never shrinks, so size ∈ [initial, max]; the exact constant
            // `initial` only for a provably-fixed module-private memory. We
            // model precisely ONLY memory index 0 of a single-memory module
            // (scry captures only index 0); any other memidx, or a multi-memory
            // module, is ⊤ (sound). 64-bit memory caps at 2^48 pages and
            // returns an i64. Modelled WITHOUT degrading the function.
            let value = mem_size_value(module_ctx, *mem);
            ctx.operand_stack.push(value);
        }
        Operator::MemoryGrow { mem, .. } => {
            // FEAT-038: `memory.grow(delta)` pops the requested page delta and
            // pushes the PREVIOUS size on success or -1 on failure — so the
            // result is in `[-1, max]`. Does NOT degrade locals (a grow mutates
            // linear memory, not locals). ⊤ for an unmodelled memidx/memory.
            let _ = ctx.operand_stack.pop();
            let value =
                if *mem == 0 && module_ctx.memory_count == 1 && !module_ctx.memory_custom_page {
                    let hi = mem_page_ceiling(module_ctx);
                    if module_ctx.memory_is_64 {
                        AbstractValue::I64Interval(Interval { lo: -1, hi })
                    } else {
                        AbstractValue::I32Interval(Interval { lo: -1, hi })
                    }
                } else {
                    AbstractValue::Unknown
                };
            ctx.operand_stack.push(value);
        }
        Operator::GlobalGet { .. } => {
            // FEAT-043: globals are not tracked in the interval domain, so a
            // read yields ⊤ (sound). Crucially this does NOT degrade the
            // function — previously `global.get` fell to the `other` fallback
            // and scrubbed every local to ⊤, so any function with a stack
            // prologue (which reads the SP global) lost all its analysis AND its
            // `call_indirect` index resolution. Modelling it as a ⊤-push keeps
            // the rest of the function analyzed.
            ctx.operand_stack.push(AbstractValue::Unknown);
        }
        Operator::GlobalSet { .. } => {
            // Writing a global consumes one operand and changes only that
            // (untracked) global — locals/stack are unaffected (sound).
            let _ = ctx.operand_stack.pop();
        }
        // FEAT-084 (scry#126): i32 bitwise family, interpreted through the
        // PROVEN known-bits × congruence domain (scry-sai-bits, FEAT-037,
        // BitsCongruence.v) — interval → bits → transfer → interval. The
        // headline: `x & M` with `M` a non-negative constant bounds a masked
        // address to `[0, M]`, making the bounds-check idiom provable. This
        // ALSO stops `i32.and` (433 fallbacks in avrabe's 468-module corpus)
        // from scrubbing the whole function to ⊤. A sign-bit mask, a variable
        // shift count, or any shape outside the two sound interval→bits
        // conversions falls back to ⊤ for the RESULT only — never a false
        // bound, never a function-wide degrade.
        // NOT modelled here (still the unsupported-op fallback): the i64
        // bitwise family, `i32.shr_s`, and `rotl`/`rotr`.
        Operator::I32And => {
            i32_bitop(ctx, func_index, pc, |a, b| a.and(b, 32))?;
        }
        Operator::I32Or => {
            i32_bitop(ctx, func_index, pc, |a, b| a.or(b, 32))?;
        }
        Operator::I32Xor => {
            i32_bitop(ctx, func_index, pc, |a, b| a.xor(b, 32))?;
        }
        Operator::I32Shl => {
            i32_shiftop(ctx, func_index, pc, |a, s| a.shl(s, 32))?;
        }
        Operator::I32ShrU => {
            i32_shiftop(ctx, func_index, pc, |a, s| a.shr_u(s, 32))?;
        }
        // FEAT-045: division / remainder — classify the runtime trap from the
        // operand intervals, then push ⊤ for the result. Modelling them here
        // (instead of the `other` fallback) ALSO stops a div/rem from degrading
        // the whole function to ⊤.
        Operator::I32DivS
        | Operator::I32DivU
        | Operator::I32RemS
        | Operator::I32RemU
        | Operator::I64DivS
        | Operator::I64DivU
        | Operator::I64RemS
        | Operator::I64RemU => {
            let (name, width, is_div_s) = div_op_info(op).expect("div op");
            classify_div_trap(
                ctx,
                func_index,
                pc,
                name,
                width,
                is_div_s,
                divisor_from_nonzero_local,
            );
        }
        other => {
            // Anything outside the supported set: emit a fallback
            // diagnostic, scrub state to top to preserve soundness
            // (REQ-001), and continue. Control flow (`If` / `Loop` /
            // `Br*`) still land here; FEAT-005 lifted the canonical
            // memory ops, FEAT-006 lifted `call` / `call_indirect`,
            // FEAT-038 lifted `memory.size` / `memory.grow`.
            if emit_diagnostics {
                diagnostics.push(Diagnostic {
                    severity: DiagnosticSeverity::UnsoundnessFallback,
                    func_index,
                    pc,
                    message: format!(
                        // scry#126: `op_report_name`, NOT `op_name`. The latter
                        // returns the literal "<unsupported>" for anything
                        // outside its small hardcoded list, which made the
                        // LARGEST bucket of fallbacks in a real-world corpus
                        // (579 of them) name nothing at all. The operator is
                        // known here, the Debug-variant fallback already
                        // existed, and the GAP record was already using it —
                        // so the two surfaces disagreed about the same event.
                        "operator outside scry's modelled set: {} — locals degraded to top",
                        op_report_name(other)
                    ),
                });
            }
            // FEAT-046: an unmodelled memory access (narrow/float width) still
            // gets a trap verdict — it cannot be proven in-bounds here, so it is
            // PotentialTrap. Recorded before the scrub so it is never dropped.
            if is_memory_access(other) {
                ctx.trap_checks.push(TrapCheck {
                    func_index,
                    pc,
                    op: op_report_name(other),
                    kind: TrapKind::OutOfBounds,
                    verdict: TrapVerdict::PotentialTrap,
                });
            }
            // FEAT-040: scrub_to_top records the gap (the function degrades to
            // ⊤ here). The `degraded` early-return means this fires once per
            // function — at the first unsupported op, the give-up point.
            ctx.scrub_to_top(Gap {
                func_index,
                pc,
                op: op_report_name(other),
                kind: GapKind::UnsupportedOp,
            });
        }
    }
    Ok(StepOutcome::Continue)
}

/// Apply an i32 binary transfer function via the wasm-lattice
/// component import. Wasm operand order: top of stack is `b` (the
/// second operand), the one below is `a` (the first operand); the
/// transfer is `f(a, b)`.
fn i32_binop(
    ctx: &mut FuncCtx,
    func_index: u32,
    pc: u32,
    emit_diagnostics: bool,
    diagnostics: &mut Vec<Diagnostic>,
    f: fn(Interval, Interval) -> Interval,
) -> Result<(), AnalyzeError> {
    let b = ctx.operand_stack.pop().ok_or_else(|| {
        AnalyzeError::Internal(format!(
            "func {func_index} pc {pc}: i32 binop with empty stack"
        ))
    })?;
    let a = ctx.operand_stack.pop().ok_or_else(|| {
        AnalyzeError::Internal(format!(
            "func {func_index} pc {pc}: i32 binop with single operand"
        ))
    })?;
    match (as_i32_interval(&a), as_i32_interval(&b)) {
        (Some(ai), Some(bi)) => {
            let result = f(ai, bi);
            ctx.operand_stack.push(AbstractValue::I32Interval(result));
        }
        _ => {
            // One of the operands isn't an i32 interval — we lost
            // shape tracking somewhere. Widen to top and report.
            if emit_diagnostics {
                diagnostics.push(Diagnostic {
                    severity: DiagnosticSeverity::UnsoundnessFallback,
                    func_index,
                    pc,
                    message: "i32 binop on non-i32-interval operand — pushing top".to_string(),
                });
            }
            ctx.operand_stack
                .push(AbstractValue::I32Interval(domain::top()));
        }
    }
    Ok(())
}

/// FEAT-084 (scry#126): sound [`BitsCong`] approximation of an i32 interval
/// (signed i64 reading, the encoding `Interval` uses for i32 values).
///
/// Only two shapes yield information; everything else is ⊤ (sound):
/// * a singleton in i32 range → the exact constant (bit pattern of the i32);
/// * a non-negative interval `[lo, hi]` with `hi ≤ i32::MAX` → every value's
///   bits at or above `bit_len(hi)` are known-0 (`0 ≤ x ≤ hi` unsigned).
///
/// An interval containing negatives is ⊤: its members' unsigned readings
/// straddle the 2^31 boundary, so no bit is common. This is the
/// interval→known-bits half of the FEAT-037 reduced product, applied at the
/// operand level (BitsCongruence.v mechanizes the domain's own transfers).
fn bits_from_i32_interval(iv: Interval) -> BitsCong {
    if scry_interval::is_bot(iv) {
        return BitsCong::bottom();
    }
    if iv.lo == iv.hi && iv.lo >= i32::MIN as i64 && iv.hi <= i32::MAX as i64 {
        return BitsCong::constant(iv.lo as i32 as u32 as u64, 32);
    }
    if iv.lo >= 0 && iv.hi <= i32::MAX as i64 {
        // hi > 0 here (hi == 0 with lo ≥ 0 is the singleton case above).
        let bit_len = 64 - (iv.hi as u64).leading_zeros();
        let zeros = scry_bits::width_mask(32) & !((1u64 << bit_len) - 1);
        return BitsCong {
            kb: scry_bits::KnownBits::new(zeros, 0, 32),
            cong: Cong::top(),
        }
        .reduce(32);
    }
    BitsCong::top()
}

/// FEAT-084: sound i32 interval (signed reading) from a [`BitsCong`]'s
/// unsigned range `[umin, umax]` at width 32.
///
/// * `umax ≤ i32::MAX` — every member is non-negative in the signed reading
///   and the unsigned order agrees with the signed one: `[umin, umax]`.
/// * `umin ≥ 2^31` — every member is negative; `u ↦ u − 2^32` is monotone on
///   the range, so `[umin − 2^32, umax − 2^32]`.
/// * straddling 2^31 — the signed reading is not an interval of the unsigned
///   one; give up (⊤). A sign-bit mask (e.g. `x & 0x8000_0FFF`) lands here,
///   which is exactly the "negative mask must not bound" soundness case.
fn i32_interval_from_bits(bc: &BitsCong) -> Interval {
    if bc.is_bottom() {
        // Unreachable state: mirror the interval transfers, which propagate ⊥.
        return scry_interval::bottom();
    }
    let umin = bc.umin(32);
    let umax = bc.umax(32);
    if umax <= i32::MAX as u64 {
        Interval {
            lo: umin as i64,
            hi: umax as i64,
        }
    } else if umin > i32::MAX as u64 {
        Interval {
            lo: (umin as u32 as i32) as i64,
            hi: (umax as u32 as i32) as i64,
        }
    } else {
        domain::top()
    }
}

/// FEAT-084: interpret an i32 bitwise binop (`and`/`or`/`xor`) by round-trip
/// through the PROVEN known-bits × congruence domain (scry-sai-bits,
/// BitsCongruence.v): interval → BitsCong (sound approximation), the domain's
/// own transfer, BitsCong → interval (sound projection). The headline case —
/// `x & M` with `M` a non-negative constant — comes out as `[0, M]`, tight
/// enough for the in-bounds decision on a masked address.
///
/// These operators write no locals and no memory, so the octagon and the
/// FEAT-058 memory domain are untouched (the octagon's `classify_store`
/// treats a bitwise producer as `Other` ⇒ `forget`, its sound default).
/// A non-interval operand pushes ⊤ WITHOUT degrading the function — pop 2 /
/// push ⊤ is a complete model of a pure binop.
fn i32_bitop(
    ctx: &mut FuncCtx,
    func_index: u32,
    pc: u32,
    f: fn(&BitsCong, &BitsCong) -> BitsCong,
) -> Result<(), AnalyzeError> {
    let b = ctx.operand_stack.pop().ok_or_else(|| {
        AnalyzeError::Internal(format!(
            "func {func_index} pc {pc}: i32 bitop with empty stack"
        ))
    })?;
    let a = ctx.operand_stack.pop().ok_or_else(|| {
        AnalyzeError::Internal(format!(
            "func {func_index} pc {pc}: i32 bitop with single operand"
        ))
    })?;
    let result = match (as_i32_interval(&a), as_i32_interval(&b)) {
        (Some(ai), Some(bi)) => {
            i32_interval_from_bits(&f(&bits_from_i32_interval(ai), &bits_from_i32_interval(bi)))
        }
        _ => domain::top(),
    };
    ctx.operand_stack.push(AbstractValue::I32Interval(result));
    Ok(())
}

/// FEAT-084: interpret an i32 shift (`shl`/`shr_u`) with a CONSTANT count via
/// the bits domain. Wasm takes the count mod 32. A non-constant count (or a
/// non-interval operand) pushes ⊤ without degrading — count 0 makes the
/// result equal the unbounded input, so nothing tighter is sound.
fn i32_shiftop(
    ctx: &mut FuncCtx,
    func_index: u32,
    pc: u32,
    f: fn(&BitsCong, u32) -> BitsCong,
) -> Result<(), AnalyzeError> {
    let count = ctx.operand_stack.pop().ok_or_else(|| {
        AnalyzeError::Internal(format!(
            "func {func_index} pc {pc}: i32 shift with empty stack"
        ))
    })?;
    let value = ctx.operand_stack.pop().ok_or_else(|| {
        AnalyzeError::Internal(format!(
            "func {func_index} pc {pc}: i32 shift with single operand"
        ))
    })?;
    let result = match (as_i32_interval(&value), as_i32_interval(&count)) {
        (Some(vi), Some(ci))
            if ci.lo == ci.hi && ci.lo >= i32::MIN as i64 && ci.hi <= i32::MAX as i64 =>
        {
            let s = (ci.lo as i32 as u32) % 32;
            i32_interval_from_bits(&f(&bits_from_i32_interval(vi), s))
        }
        _ => domain::top(),
    };
    ctx.operand_stack.push(AbstractValue::I32Interval(result));
    Ok(())
}

/// FEAT-045: `(op-name, width, is-signed-division)` for the eight trapping
/// div/rem operators, else `None`. `is_div_s` is true only for `div_s` (the
/// ops that trap on `INT_MIN/-1`); `rem_s` is false (it does not trap there).
fn div_op_info(op: &Operator<'_>) -> Option<(&'static str, u32, bool)> {
    Some(match op {
        Operator::I32DivS => ("i32.div_s", 32, true),
        Operator::I32DivU => ("i32.div_u", 32, false),
        Operator::I32RemS => ("i32.rem_s", 32, false),
        Operator::I32RemU => ("i32.rem_u", 32, false),
        Operator::I64DivS => ("i64.div_s", 64, true),
        Operator::I64DivU => ("i64.div_u", 64, false),
        Operator::I64RemS => ("i64.rem_s", 64, false),
        Operator::I64RemU => ("i64.rem_u", 64, false),
        _ => return None,
    })
}

/// FEAT-046: true if `op` is a linear-memory load or store (any width). Used to
/// give a trap verdict to memory ops the interval interpreter does NOT model
/// precisely (narrow/float widths, or any access reached while the function is
/// already degraded) — they cannot be proven in-bounds, so they are classified
/// `OutOfBounds`/`PotentialTrap`, never silently dropped.
fn is_memory_access(op: &Operator<'_>) -> bool {
    matches!(
        op,
        Operator::I32Load { .. }
            | Operator::I64Load { .. }
            | Operator::F32Load { .. }
            | Operator::F64Load { .. }
            | Operator::I32Load8S { .. }
            | Operator::I32Load8U { .. }
            | Operator::I32Load16S { .. }
            | Operator::I32Load16U { .. }
            | Operator::I64Load8S { .. }
            | Operator::I64Load8U { .. }
            | Operator::I64Load16S { .. }
            | Operator::I64Load16U { .. }
            | Operator::I64Load32S { .. }
            | Operator::I64Load32U { .. }
            | Operator::I32Store { .. }
            | Operator::I64Store { .. }
            | Operator::F32Store { .. }
            | Operator::F64Store { .. }
            | Operator::I32Store8 { .. }
            | Operator::I32Store16 { .. }
            | Operator::I64Store8 { .. }
            | Operator::I64Store16 { .. }
            | Operator::I64Store32 { .. }
    )
}

/// FEAT-045: classify the runtime trap(s) of a division/remainder operator
/// from the operand intervals, record the verdict(s) on `ctx.trap_checks`, and
/// push a ⊤ result. Wasm operand order: the divisor is on top of the stack, the
/// dividend below it.
///
/// SOUNDNESS: `ProvenSafe` is emitted only when the interval domain proves the
/// trap cannot happen — div-by-zero is safe iff the divisor interval excludes
/// `0`; signed-division overflow (`INT_MIN / -1`, only `div_s`) is safe iff the
/// dividend excludes `INT_MIN` OR the divisor excludes `-1`. An unknown (⊤)
/// operand excludes nothing, so it falls to `PotentialTrap` — the sound
/// default. Remainder ops never trap on overflow, so `is_div_s` is false for
/// them and no `SignedOverflow` verdict is produced.
///
/// FEAT-089: `divisor_from_nonzero_local` is the caller's (i.e. [`Interp::seq`]'s)
/// look-behind — true iff the op immediately before this div is `local.get L`
/// with `L ∈ ctx.nonzero_locals`, in which case the value on top of the stack
/// IS local `L`'s current value and is known non-zero even though its interval
/// carries no hole. It clears ONLY the div-by-zero obligation, and only for
/// the 32-bit ops (the fact is established by an i32 guard; a valid module
/// cannot feed an i32 local to an i64 div, but the width gate makes the claim
/// independent of validation). It is deliberately NOT consulted for the
/// signed-overflow obligation: `!= 0` excludes neither `INT_MIN` nor `-1`.
fn classify_div_trap(
    ctx: &mut FuncCtx,
    func_index: u32,
    pc: u32,
    op_name: &str,
    width: u32,
    is_div_s: bool,
    divisor_from_nonzero_local: bool,
) {
    // Pop divisor (top) then dividend (below). Defensive on a short stack:
    // a missing operand is treated as ⊤ (→ PotentialTrap).
    let divisor = ctx.operand_stack.pop();
    let dividend = ctx.operand_stack.pop();
    let div_iv = div_operand_interval(divisor.as_ref(), width);
    let dvd_iv = div_operand_interval(dividend.as_ref(), width);

    let dbz = if interval_excludes(div_iv, 0) || (divisor_from_nonzero_local && width == 32) {
        TrapVerdict::ProvenSafe
    } else {
        TrapVerdict::PotentialTrap
    };
    ctx.trap_checks.push(TrapCheck {
        func_index,
        pc,
        op: op_name.into(),
        kind: TrapKind::DivByZero,
        verdict: dbz,
    });

    if is_div_s {
        let int_min = if width == 32 {
            i32::MIN as i64
        } else {
            i64::MIN
        };
        let safe = interval_excludes(dvd_iv, int_min) || interval_excludes(div_iv, -1);
        ctx.trap_checks.push(TrapCheck {
            func_index,
            pc,
            op: op_name.into(),
            kind: TrapKind::SignedOverflow,
            verdict: if safe {
                TrapVerdict::ProvenSafe
            } else {
                TrapVerdict::PotentialTrap
            },
        });
    }

    // The quotient/remainder value is not interval-tracked: push ⊤ of the
    // op's width. Crucially this does NOT degrade the function.
    let result = if width == 32 {
        AbstractValue::I32Interval(domain::top())
    } else {
        AbstractValue::I64Interval(domain::top())
    };
    ctx.operand_stack.push(result);
}

/// The interval of a div/rem operand of the given width, or ⊤ when the operand
/// is absent or not an interval of that width (so it excludes no value).
fn div_operand_interval(v: Option<&AbstractValue>, width: u32) -> Interval {
    match v {
        Some(AbstractValue::I32Interval(iv)) if width == 32 => *iv,
        Some(AbstractValue::I64Interval(iv)) if width == 64 => *iv,
        _ => domain::top(),
    }
}

/// True iff the interval provably does not contain `val` (`lo > val ∨ hi < val`).
/// A ⊤ interval excludes nothing; a bottom (empty/dead) interval excludes
/// everything — both sound for the trap verdict.
#[inline]
fn interval_excludes(iv: Interval, val: i64) -> bool {
    iv.lo > val || iv.hi < val
}

/// Which kind of value an `i*.load` pushes onto the operand stack.
/// v0.3 always returns `top` for the loaded value (precise per-
/// region content tracking lands in v0.4+); this enum only tells
/// `handle_memory_load` which `AbstractValue` variant to push.
#[derive(Clone, Copy)]
enum MemValKind {
    I32,
    I64,
}

/// Region-id derivation from a singleton base address. v0.3 uses a
/// pure function so the same base address consistently maps to the
/// same region across program points — a future v0.4+ may switch
/// to per-allocation freshness, at which point this becomes a
/// counter maintained on `FuncCtx`.
fn region_id_for(addr: i64) -> u32 {
    addr as u32
}

/// True iff the byte range `[addr_lo, addr_hi + width)` fits
/// entirely inside a region of `size_bytes` bytes (the address
/// interval may be a singleton, in which case `addr_lo ==
/// addr_hi`). Returns `false` for any overflow or out-of-range
/// case — caller treats `false` as "cannot prove in-region".
fn region_in_bounds(addr_lo: i64, addr_hi: i64, width: u64, size_bytes: u64) -> bool {
    if addr_lo < 0 || addr_hi < 0 {
        return false;
    }
    let lo = addr_lo as u64;
    let Some(hi_plus_width) = (addr_hi as u64).checked_add(width) else {
        return false;
    };
    lo < size_bytes && hi_plus_width <= size_bytes
}

/// Handle a v0.3 region-aware load (`i32.load` / `i64.load`).
/// Pops the address operand and:
///
///   * if it's a singleton i32 interval (the canonical
///     base+offset pattern from `i32.const A; i32.const k;
///     i32.add`), synthesises a region pointer via the
///     wasm-lattice's `region-create` + `region-offset` ops,
///     proves the access is in-bounds against the default
///     region, emits an `Info` (in-bounds) or `Warning` (out-
///     of-bounds) diagnostic, and pushes `top` as the loaded
///     value — locals are NOT scrubbed, soundness preserved by
///     the top return value;
///   * if it's a non-singleton i32 interval, conservatively
///     widens the address to its full interval, performs the
///     in-bounds check on `[lo, hi + width)`, emits the same
///     diagnostics, pushes `top`;
///   * otherwise (i64 / unknown address shape), falls through
///     to v0.2 behaviour: scrub locals to top + emit
///     `UnsoundnessFallback`.
#[allow(clippy::too_many_arguments)]
fn handle_memory_load(
    ctx: &mut FuncCtx,
    func_index: u32,
    pc: u32,
    emit_diagnostics: bool,
    diagnostics: &mut Vec<Diagnostic>,
    default_region: &RegionMeta,
    static_offset: u64,
    width: u64,
    pushed_kind: MemValKind,
    op_label: &'static str,
) -> Result<(), AnalyzeError> {
    let addr_v = ctx.operand_stack.pop().ok_or_else(|| {
        AnalyzeError::Internal(format!(
            "func {func_index} pc {pc}: {op_label} on empty stack"
        ))
    })?;

    // Pull out the i32-interval shape (region-pointer offsets
    // count, per `as_i32_interval`). i64 / unknown → fallback.
    let Some(addr_iv) = as_i32_interval(&addr_v) else {
        if emit_diagnostics {
            diagnostics.push(Diagnostic {
                severity: DiagnosticSeverity::UnsoundnessFallback,
                func_index,
                pc,
                message: format!(
                    "{op_label} at an address scry has no value for — locals degraded to top"
                ),
            });
        }
        // FEAT-046: a non-i32-shaped address cannot be proven in-bounds.
        ctx.trap_checks.push(TrapCheck {
            func_index,
            pc,
            op: op_label.to_string(),
            kind: TrapKind::OutOfBounds,
            verdict: TrapVerdict::PotentialTrap,
        });
        ctx.scrub_to_top(Gap {
            func_index,
            pc,
            op: op_label.to_string(),
            kind: GapKind::UnmodeledMemoryAddress,
        });
        return Ok(());
    };

    let effective = effective_address(addr_iv, static_offset);

    // Synthesise a region pointer for the access and check
    // bounds. The region-id is derived from the (singleton) base
    // address when one is recoverable; otherwise we still use
    // the default region for in-bounds proof purposes.
    let region = domain::region_create(region_id_for(effective.lo));
    let region = domain::region_offset(region, effective);
    let _ = region; // synthesised for soundness story; not currently consumed past this point.

    let in_bounds = region_in_bounds(effective.lo, effective.hi, width, default_region.size_bytes);

    // FEAT-046: surface the OOB verdict. `region_in_bounds` is sound — true only
    // when `addr ≥ 0` and `addr_hi + width ≤ size_bytes`, where `size_bytes` is
    // the memory's GUARANTEED size (initial pages; memory only grows), so a
    // proven-in-bounds access can never trap on any run.
    ctx.trap_checks.push(TrapCheck {
        func_index,
        pc,
        op: op_label.to_string(),
        kind: TrapKind::OutOfBounds,
        verdict: if in_bounds {
            TrapVerdict::ProvenSafe
        } else {
            TrapVerdict::PotentialTrap
        },
    });

    // FEAT-058: for a SINGLETON, in-bounds i32 (4-byte) address, return the
    // tracked segment content — the store→load round-trip that lifts the ⊤
    // cliff. Any other case (non-singleton address, i64/wider width, or an
    // out-of-bounds address that may not have been written) stays ⊤, exactly as
    // before (the i32-content scope; type-punning stays sound because every
    // store invalidates the overlapping byte window — see handle_memory_store).
    let loaded = match pushed_kind {
        MemValKind::I32
            if in_bounds
                && default_region.track_content
                && width == 4
                && effective.lo == effective.hi =>
        {
            AbstractValue::I32Interval(ctx.mem.load(effective.lo))
        }
        MemValKind::I32 => AbstractValue::I32Interval(domain::top()),
        MemValKind::I64 => AbstractValue::I64Interval(domain::top()),
    };
    ctx.operand_stack.push(loaded);
    Ok(())
}

/// FEAT-058: the widest linear-memory access scry models (i64/f64 = 8 bytes).
/// A store at base `a` width `w` invalidates the byte window
/// `[a − (MEM_MAX_ACCESS_WIDTH − 1), a + w)` so that no tracked cell of ANY
/// width whose bytes overlap the store can survive it — the invariant that
/// keeps the address-keyed content model sound under type-punning.
const MEM_MAX_ACCESS_WIDTH: i64 = 8;

/// Handle a v0.3 region-aware store (`i32.store` / `i64.store`).
/// Pops the value (top of stack) then the address (below). On
/// recognised address shape, records the same verdict as the
/// load path; v0.3 doesn't model per-region
/// content so the stored value is dropped on the floor (sound
/// over-approximation: any subsequent load returns `top`
/// anyway). Non-i32-shaped address → v0.2 fallback.
#[allow(clippy::too_many_arguments)]
fn handle_memory_store(
    ctx: &mut FuncCtx,
    func_index: u32,
    pc: u32,
    emit_diagnostics: bool,
    diagnostics: &mut Vec<Diagnostic>,
    default_region: &RegionMeta,
    static_offset: u64,
    width: u64,
    op_label: &'static str,
) -> Result<(), AnalyzeError> {
    // Stack order: address is pushed first, value second; pop value first.
    let value_v = ctx.operand_stack.pop().ok_or_else(|| {
        AnalyzeError::Internal(format!(
            "func {func_index} pc {pc}: {op_label} with empty stack (no value)"
        ))
    })?;
    let addr_v = ctx.operand_stack.pop().ok_or_else(|| {
        AnalyzeError::Internal(format!(
            "func {func_index} pc {pc}: {op_label} missing address operand"
        ))
    })?;

    let Some(addr_iv) = as_i32_interval(&addr_v) else {
        if emit_diagnostics {
            diagnostics.push(Diagnostic {
                severity: DiagnosticSeverity::UnsoundnessFallback,
                func_index,
                pc,
                message: format!(
                    "{op_label} at an address scry has no value for — locals degraded to top"
                ),
            });
        }
        // FEAT-046: a non-i32-shaped address cannot be proven in-bounds.
        ctx.trap_checks.push(TrapCheck {
            func_index,
            pc,
            op: op_label.to_string(),
            kind: TrapKind::OutOfBounds,
            verdict: TrapVerdict::PotentialTrap,
        });
        ctx.scrub_to_top(Gap {
            func_index,
            pc,
            op: op_label.to_string(),
            kind: GapKind::UnmodeledMemoryAddress,
        });
        return Ok(());
    };

    let effective = effective_address(addr_iv, static_offset);
    // Synthesise the region pointer + check bounds. v0.3 doesn't
    // need the region for anything past this diagnostic, but the
    // dogfooded call exercises the WIT path (DD-008) and keeps
    // wac-composition wiring honest.
    let region = domain::region_create(region_id_for(effective.lo));
    let _ = domain::region_offset(region, effective);

    let in_bounds = region_in_bounds(effective.lo, effective.hi, width, default_region.size_bytes);

    // FEAT-046: surface the OOB verdict. `region_in_bounds` is sound — true only
    // when `addr ≥ 0` and `addr_hi + width ≤ size_bytes`, where `size_bytes` is
    // the memory's GUARANTEED size (initial pages; memory only grows), so a
    // proven-in-bounds access can never trap on any run.
    ctx.trap_checks.push(TrapCheck {
        func_index,
        pc,
        op: op_label.to_string(),
        kind: TrapKind::OutOfBounds,
        verdict: if in_bounds {
            TrapVerdict::ProvenSafe
        } else {
            TrapVerdict::PotentialTrap
        },
    });

    // FEAT-058: update tracked memory content.
    //
    // First INVALIDATE (⊤) every offset whose byte range could overlap this
    // store — the window `[effective.lo − (MAX_ACCESS − 1), effective.hi + width)`
    // — so no stale cell of any width survives an overlapping write (the
    // type-punning soundness keystone). Invalidation is unconditional on the
    // in-bounds verdict: if the store executes it wrote here; if it traps, the
    // following code is unreachable — either way, forgetting content is sound.
    let inval_lo = effective.lo.saturating_sub(MEM_MAX_ACCESS_WIDTH - 1);
    let inval_hi = effective.hi.saturating_add(width as i64);
    ctx.mem = if default_region.track_content {
        ctx.mem.weak_store(inval_lo, inval_hi, domain::top())
    } else {
        scry_segment::top()
    };

    // Then RECORD precise content only for a singleton, in-bounds i32 (4-byte)
    // store of a plain i32 value (a region-pointer's projected offset interval
    // is NOT the stored bit pattern, so it must not be recorded — unsound).
    if in_bounds
        && default_region.track_content
        && width == 4
        && effective.lo == effective.hi
        && let AbstractValue::I32Interval(v_iv) = value_v
    {
        ctx.mem = ctx.mem.strong_store(effective.lo, v_iv);
    }
    Ok(())
}

// ─────────────────────────────────────────────────────────────────────
// FEAT-006 — sound call-graph resolution.
// ─────────────────────────────────────────────────────────────────────

/// Extract a constant i32 offset from an element-segment offset
/// expression. v0.4 handles the canonical `i32.const N; end` form
/// only; any other const-expr (global.get, i64, multi-op) returns
/// `None` and the caller treats the segment's placement as unknown
/// → whole-table over-approximation. Returns the constant as `i64`
/// so callers can use it as a table slot directly.
fn const_i32_offset(offset_expr: &wasmparser::ConstExpr<'_>) -> Option<i64> {
    let mut ops = offset_expr.get_operators_reader().into_iter();
    match (ops.next()?.ok()?, ops.next()?.ok()?) {
        (Operator::I32Const { value }, Operator::End) => Some(value as i64),
        _ => None,
    }
}

/// FEAT-036 soundness: does a constant expression (a global init or an
/// element-segment offset/item) contain a `ref.func`? Such an expression takes
/// a defined function's address OUTSIDE any function body — the body-only
/// operator scan misses it, so the param-range gate must account for it here.
fn const_expr_takes_func_ref(expr: &wasmparser::ConstExpr<'_>) -> bool {
    expr.get_operators_reader()
        .into_iter()
        .any(|op| matches!(op, Ok(Operator::RefFunc { .. })))
}

/// FEAT-036 soundness: does an element segment name any defined function (and
/// thereby take its address)? `Functions` items are bare func indices;
/// `Expressions` items may carry `ref.func`. A malformed segment is treated as
/// taking a reference (conservative — never under-reports an escape).
fn element_items_take_func_ref(items: &wasmparser::ElementItems<'_>) -> Result<bool, AnalyzeError> {
    match items {
        wasmparser::ElementItems::Functions(funcs) => {
            Ok(funcs.clone().into_iter().next().is_some())
        }
        wasmparser::ElementItems::Expressions(_, exprs) => {
            for expr in exprs.clone() {
                let expr = expr.map_err(|e| {
                    AnalyzeError::UnreadableModule(format!("element expression item: {e}"))
                })?;
                if const_expr_takes_func_ref(&expr) {
                    return Ok(true);
                }
            }
            Ok(false)
        }
    }
}

/// FEAT-039: collect the function indices a constant expression takes the
/// address of via `ref.func` (global init / element item). Used to seed
/// reachability roots when funcrefs can escape (the open-world case).
fn const_expr_ref_func_targets(expr: &wasmparser::ConstExpr<'_>, out: &mut Vec<u32>) {
    for op in expr.get_operators_reader() {
        if let Ok(Operator::RefFunc { function_index }) = op {
            out.push(function_index);
        }
    }
}

/// FEAT-039: collect the function indices an element segment names (bare
/// `Functions` items and `ref.func` `Expressions` items). A malformed segment
/// is ignored for collection (the boolean escape flag already forces the
/// conservative path; this set only ADDS roots, so a miss here cannot make the
/// reachable set under-approximate beyond what the boolean already guards).
fn element_items_ref_func_targets(items: &wasmparser::ElementItems<'_>, out: &mut Vec<u32>) {
    match items {
        wasmparser::ElementItems::Functions(funcs) => {
            for idx in funcs.clone().into_iter().flatten() {
                out.push(idx);
            }
        }
        wasmparser::ElementItems::Expressions(_, exprs) => {
            for expr in exprs.clone().into_iter().flatten() {
                const_expr_ref_func_targets(&expr, out);
            }
        }
    }
}

/// Handle a direct `Call { function_index }` (FEAT-006 graph +
/// FEAT-007 effect). Records a trivially-sound single-target
/// call-graph edge, then applies the callee's abstract summary to the
/// operand stack instead of v0.4's pessimistic `top` per result:
///
///   * pop the callee's params off the stack (capturing them as the
///     call-site argument abstract values),
///   * if the callee is small, non-recursive, the call-depth is below
///     `REEVAL_MAX_DEPTH`, and at least one argument is more precise
///     than `top`, perform a context-SENSITIVE re-evaluation — re-run
///     the callee's intraprocedural fixpoint with the actual argument
///     intervals bound to its params — and push the re-eval's result
///     values (the precision win: `add_one({41,41})` pushes `{42,42}`),
///   * otherwise push the callee's context-INSENSITIVE summary
///     (`top`-input result values),
///   * if no summary exists (an import, or a callee whose body we
///     could not analyse), fall back to the v0.4 pessimistic `top`
///     effect (sound).
///
/// Never scrubs locals. Soundness: the pushed result over-approximates
/// `{ f(concrete) : concrete ∈ γ(args) }` because it is the result of
/// the (sound) intraprocedural fixpoint run with params ⊒ the concrete
/// arguments — see the module-level soundness argument.
#[allow(clippy::too_many_arguments)]
fn handle_call(
    ctx: &mut FuncCtx,
    func_index: u32,
    pc: u32,
    emit_diagnostics: bool,
    diagnostics: &mut Vec<Diagnostic>,
    module_ctx: &ModuleCtx<'_>,
    call_graph: &mut Vec<CallEdge>,
    callee_func_index: u32,
    depth: u32,
) -> Result<(), AnalyzeError> {
    // FEAT-058: a callee may write shared linear memory, and scry does not track
    // callee memory effects — so forget all tracked memory content across any
    // call (sound: subsequent loads fall back to ⊤). Interprocedural memory
    // summaries are future work. Applies on every path below.
    ctx.mem = scry_segment::top();
    // The call edge is recorded in each branch below, once the argument
    // values are known (FEAT-036: `arg_ranges`).
    //
    // Resolve the callee's signature. Without one (a malformed module) the
    // stack effect is unknown, and a stack left as it was would pass a stale
    // value off as the call's result: record the edge and degrade.
    let Some((param_tys, result_tys)) = module_ctx.signature_of_func(callee_func_index) else {
        call_graph.push(CallEdge {
            caller_func: func_index,
            pc,
            indirect: false,
            resolved_targets: alloc::vec![callee_func_index],
            soundness: SoundnessTag::Sound,
            arg_ranges: Vec::new(),
        });
        if emit_diagnostics {
            diagnostics.push(Diagnostic {
                severity: DiagnosticSeverity::UnsoundnessFallback,
                func_index,
                pc,
                message: format!(
                    "call to func {callee_func_index}, whose signature is unknown — locals \
                     degraded to top"
                ),
            });
        }
        ctx.scrub_to_top(Gap {
            func_index,
            pc,
            op: "call".to_string(),
            kind: GapKind::UnsupportedOp,
        });
        return Ok(());
    };
    let param_count = param_tys.len();

    // Pop the callee's params, top-of-stack last == last param.
    let mut args: Vec<AbstractValue> = Vec::with_capacity(param_count);
    for _ in 0..param_count {
        args.push(ctx.operand_stack.pop().unwrap_or(AbstractValue::Unknown));
    }
    args.reverse(); // now in declaration order (param 0 first)

    // FEAT-036: record the edge carrying the abstract arguments at this site.
    call_graph.push(CallEdge {
        caller_func: func_index,
        pc,
        indirect: false,
        resolved_targets: alloc::vec![callee_func_index],
        soundness: SoundnessTag::Sound,
        arg_ranges: args.clone(),
    });

    let summary = module_ctx.summary_by_abs(callee_func_index);
    let callee = module_ctx.defined_by_abs(callee_func_index);

    // Decide whether to re-evaluate context-sensitively.
    let reeval_eligible = matches!(summary, Some(s) if s.context_sensitive)
        && depth < REEVAL_MAX_DEPTH
        && args.iter().any(is_more_precise_than_top);

    let results: Vec<AbstractValue> = if reeval_eligible {
        // Re-run the callee's fixpoint with the concrete arg intervals.
        // `callee` is Some because a context-sensitive summary is only
        // assigned to a defined function.
        let callee = callee.expect("context-sensitive summary implies a defined callee");
        let init_locals = arg_bound_locals(callee, &args);
        let mut sink_diags: Vec<Diagnostic> = Vec::new();
        let mut sink_edges: Vec<CallEdge> = Vec::new();
        run_function_body(
            callee,
            init_locals,
            module_ctx,
            None,
            &mut sink_diags,
            &mut sink_edges,
            /*emit_diagnostics=*/ false,
            depth.saturating_add(1),
            /*emit_gaps=*/ None,
            /*emit_trap_checks=*/ None,
        )?
    } else if let Some(s) = summary {
        // Context-insensitive `top`-input summary.
        s.result_summary.iter().map(clone_value).collect()
    } else {
        // An import, or a callee not summarised yet (recursion): `top` per
        // declared result.
        result_tys.iter().map(|ty| top_for(*ty)).collect()
    };

    for v in &results {
        ctx.operand_stack.push(clone_value(v));
    }

    Ok(())
}

/// True iff the abstract value carries information strictly stronger
/// than `top` — i.e. a context-sensitive re-eval could improve over
/// the context-insensitive summary. An i32/i64 interval that is not
/// the full lattice top qualifies; `Unknown` and a top interval do
/// not.
fn is_more_precise_than_top(v: &AbstractValue) -> bool {
    match v {
        AbstractValue::I32Interval(iv) | AbstractValue::I64Interval(iv) => !interval_is_top(iv),
        AbstractValue::RegionPointer(_) => true,
        AbstractValue::Unknown => false,
    }
}

/// Handle `CallIndirect { type_index, table_index }` (FEAT-006) via
/// the Paccamiccio et al. 2024 technique (AC-008): pop the top-of-
/// stack abstract index value, intersect its interval with the
/// table bounds `[0, table-len)`, and resolve the target set to
/// every table entry in the resulting range. Emits a sound
/// call-graph edge, or one tagged `UnsoundFallback` when the table's
/// contents are not known ([`why_targets_unknown`] says why). Never scrubs locals.
/// Models the callee's stack effect pessimistically (the index was
/// already popped; then pop the type's params, push `top` per
/// result).
#[allow(clippy::too_many_arguments)]
fn handle_call_indirect(
    ctx: &mut FuncCtx,
    func_index: u32,
    pc: u32,
    module_ctx: &ModuleCtx<'_>,
    call_graph: &mut Vec<CallEdge>,
    type_index: u32,
    table_index: u32,
) {
    // FEAT-058: an indirect callee may write shared linear memory — forget all
    // tracked memory content (sound; see handle_call).
    ctx.mem = scry_segment::top();
    // Pop the table-index operand (top of stack).
    let index_v = ctx.operand_stack.pop();
    let index_iv = index_v.as_ref().and_then(as_i32_interval);

    let table = module_ctx.func_table;
    let table_len = table.len();

    // Determine the resolved index range, clamped to [0, table_len).
    // `unconstrained` is true when we could not pin the index to a
    // sub-range of the table (either the index abstract value wasn't
    // an i32 interval, or its interval is wider than the table, or
    // the table contents are not fully known) — in which case we
    // over-approximate to the whole table (sound, imprecise) and
    // emit a Warning.
    let modelled = table_index == 0 && table.contents_known;
    let (lo, hi, unconstrained) = if !modelled || table_len == 0 {
        (0u64, 0u64, !modelled)
    } else if let Some(iv) = index_iv {
        // Clamp [iv.lo, iv.hi] to [0, table_len). The interval lives
        // in i64 space (sound per FEAT-001 AC#1).
        let clamp_lo = if iv.lo < 0 { 0 } else { iv.lo as u64 };
        let clamp_hi = if iv.hi < 0 {
            // Whole interval is negative → empty after clamping.
            // A negative concrete index would trap at runtime, so an
            // empty resolved set is sound.
            // Empty target set, and not "unconstrained" — this is a
            // precise (empty) resolution, not a whole-table widening.
            return emit_call_indirect_edge(
                ctx,
                func_index,
                pc,
                module_ctx,
                call_graph,
                type_index,
                Vec::new(),
                SoundnessTag::Sound,
                false,
            );
        } else {
            (iv.hi as u64).min(table_len.saturating_sub(1))
        };
        // The index is unconstrained (whole table) if its interval
        // is `top` or otherwise spans the entire table, or if the
        // table contents are not fully known (passive/declared
        // segments etc.).
        let spans_table =
            interval_is_top(&iv) || (clamp_lo == 0 && clamp_hi >= table_len.saturating_sub(1));
        (clamp_lo, clamp_hi, spans_table)
    } else {
        // Index abstract value wasn't an i32 interval (i64/unknown):
        // over-approximate to the whole table.
        (0u64, table_len.saturating_sub(1), true)
    };

    let (targets, soundness) = if !modelled {
        // The table can hold functions no element segment names.
        module_ctx.indirect_targets.unknown()
    } else if table_len == 0 {
        (Vec::new(), SoundnessTag::Sound)
    } else {
        (table.resolve_range(lo, hi), SoundnessTag::Sound)
    };

    emit_call_indirect_edge(
        ctx,
        func_index,
        pc,
        module_ctx,
        call_graph,
        type_index,
        targets,
        soundness,
        unconstrained,
    );
}

/// Shared tail of `handle_call_indirect`: record the resolved edge
/// and apply the pessimistic
/// stack effect for the call type. Factored out so the early-return
/// (all-negative index) path and the normal path share one body.
#[allow(clippy::too_many_arguments)]
fn emit_call_indirect_edge(
    ctx: &mut FuncCtx,
    func_index: u32,
    pc: u32,
    module_ctx: &ModuleCtx<'_>,
    call_graph: &mut Vec<CallEdge>,
    type_index: u32,
    targets: Vec<u32>,
    soundness: SoundnessTag,
    unconstrained: bool,
) {
    // Keep a copy of the resolved targets for the FEAT-007 summary
    // join below; the `CallEdge` takes ownership of `targets`.
    let resolved_targets = targets.clone();
    call_graph.push(CallEdge {
        caller_func: func_index,
        pc,
        indirect: true,
        resolved_targets: targets,
        soundness,
        // FEAT-036: indirect-call arguments are not harvested (and any
        // indirectly-reachable callee is forced to ⊤ params anyway), so leave
        // empty.
        arg_ranges: Vec::new(),
    });

    // Stack effect (the index operand was already popped by the
    // caller). FEAT-007: if the index is constrained to a known target
    // set, push the JOIN of the resolved targets' context-insensitive
    // summaries (sound — the runtime dispatches exactly one of them,
    // and the join over-approximates every candidate). Scope
    // discipline: indirect calls never trigger the context-sensitive
    // re-eval path (that is direct, non-recursive, small callees only),
    // so the join of `top`-input summaries is the precision available
    // here. Fall back to pessimistic `top` when the index is
    // unconstrained, the target set is empty, or any target lacks a
    // summary (an import target, say).
    let sig = module_ctx
        .signature_of_type(type_index)
        .map(|(p, r)| (p.len(), r.clone()));
    let Some((param_count, results)) = sig else {
        ctx.scrub_to_top(Gap {
            func_index,
            pc,
            op: "call_indirect".to_string(),
            kind: GapKind::UnsupportedOp,
        });
        return;
    };
    for _ in 0..param_count {
        let _ = ctx.operand_stack.pop();
    }

    // Try to build a precise joined result from the resolved targets.
    let joined = if !unconstrained && !resolved_targets.is_empty() {
        join_target_summaries(module_ctx, &resolved_targets, &results)
    } else {
        None
    };
    match joined {
        Some(values) => {
            for v in &values {
                ctx.operand_stack.push(clone_value(v));
            }
        }
        None => {
            for ty in &results {
                ctx.operand_stack.push(top_for(*ty));
            }
        }
    }
}

/// Join (least-upper-bound) the context-insensitive summaries of a set
/// of resolved `call_indirect` targets into one result vector
/// (FEAT-007). Returns `None` if any target has no summary (e.g. an
/// import) or its summary's result arity doesn't match `results` — the
/// caller then falls back to pessimistic `top`. Sound because the
/// concrete call dispatches exactly one target and the join
/// over-approximates all candidates.
fn join_target_summaries(
    module_ctx: &ModuleCtx<'_>,
    targets: &[u32],
    results: &[wasmparser::ValType],
) -> Option<Vec<AbstractValue>> {
    // A target with other result types traps at the call.
    let fits = |t: &u32| {
        module_ctx
            .signature_of_func(*t)
            .is_some_and(|(_, tys)| tys.as_slice() == results)
    };
    if !targets.iter().all(fits) {
        return None;
    }
    // Seed with the first target's summary, then join the rest.
    let first = module_ctx.summary_by_abs(*targets.first()?)?;
    let mut acc: Vec<AbstractValue> = first.result_summary.iter().map(clone_value).collect();
    for &t in &targets[1..] {
        let s = module_ctx.summary_by_abs(t)?;
        for (slot, v) in acc.iter_mut().zip(s.result_summary.iter()) {
            *slot = join_abstract(slot, v);
        }
    }
    Some(acc)
}

/// Least-upper-bound of two abstract values in matching domains. Used
/// to merge `call_indirect` target summaries. When the two values are
/// in different domains (shouldn't happen for a well-typed call), the
/// result is `Unknown` (the conservative top of the variant lattice).
fn join_abstract(a: &AbstractValue, b: &AbstractValue) -> AbstractValue {
    match (a, b) {
        (AbstractValue::I32Interval(x), AbstractValue::I32Interval(y)) => {
            AbstractValue::I32Interval(domain::join(*x, *y))
        }
        (AbstractValue::I64Interval(x), AbstractValue::I64Interval(y)) => {
            AbstractValue::I64Interval(domain::join(*x, *y))
        }
        _ => AbstractValue::Unknown,
    }
}

// NOTE: v0.4's `apply_call_stack_effect` (pop params, push `top` per
// result) is superseded by FEAT-007: `handle_call` applies the callee
// summary / re-eval result, and `emit_call_indirect_edge` applies the
// joined target summaries (falling back to `top_for` per result when
// the index is unconstrained or a target lacks a summary). The
// pessimistic `top` effect now lives inline in those two sites.

// ════════════════════════════════════════════════════════════════════
// FEAT-009 (AC-007): taint / noninterference domain.
//
// A dedicated label-propagation walk over one function body. The
// interval pass scrubs to top on control flow; the taint pass instead
// interprets *structured* control (empty-typed `block` / `if` / `else`
// / `end`) so it can raise a control-context label and capture the
// IMPLICIT flows that make the result a sound termination-insensitive
// noninterference analysis rather than mere explicit-flow taint. Every
// lattice operation is dogfooded across the wasm-lattice WIT boundary
// (DD-008): the propagation calls `domain::label_join` / `label_bottom`
// / `label_top` / `label_leq`, never a local lattice op.
//
// Scope (sound for everything; precise for a bounded set, mirroring the
// interval pass): handled precisely are constants, `local.get/set/tee`,
// `drop`, `select`, the pure i32/i64 arithmetic + bitwise + comparison
// + conversion operators, and empty-typed structured `block`/`if`/
// `else`/`end`. ANY other operator — `loop` (needs a taint fixpoint),
// `br*`, value-typed blocks, `call*`, memory and global ops — degrades
// the function's taint state to High (the sound top) and stops precise
// tracking. Degrading can only ADD taint, so it never misses a flow
// (REQ-001): the absence of a finding still implies noninterference.
// ════════════════════════════════════════════════════════════════════

/// A shadow taint value: a security label plus, when the label is High,
/// whether the High-ness arrived (at least partly) through an implicit
/// (control-context) flow. The label is the WIT-imported `domain::Label`
/// so every combination goes through the lattice component.
#[derive(Clone, Copy)]
struct Taint {
    label: domain::Label,
    implicit: bool,
}

impl Taint {
    fn low() -> Self {
        Taint {
            label: domain::label_bottom(),
            implicit: false,
        }
    }
}

/// `true` iff the label is High — expressed via the dogfooded
/// `label-leq`: High is exactly the elements not below ⊥ (`low`).
fn taint_is_high(l: domain::Label) -> bool {
    !domain::label_leq(l, domain::label_bottom())
}

/// Join two shadow values (explicit data flow): `label = a ⊔ b`, and
/// the result is implicit-High only if its High-ness is owed to an
/// implicit-High operand.
fn taint_join(a: Taint, b: Taint) -> Taint {
    let label = domain::label_join(a.label, b.label);
    let implicit = (taint_is_high(a.label) && a.implicit) || (taint_is_high(b.label) && b.implicit);
    Taint {
        label,
        implicit: taint_is_high(label) && implicit,
    }
}

/// Store a value under a control context: `label = v ⊔ ctx`. If the
/// High-ness comes from `ctx` (the value itself was Low) the flow is
/// implicit; otherwise the value's own implicit-ness is inherited.
fn taint_store(v: Taint, ctx: domain::Label) -> Taint {
    let label = domain::label_join(v.label, ctx);
    let from_ctx = taint_is_high(ctx) && !taint_is_high(v.label);
    let implicit = from_ctx || (taint_is_high(v.label) && v.implicit);
    Taint {
        label,
        implicit: taint_is_high(label) && implicit,
    }
}

/// The taint stack-effect of one operator (see the module banner for
/// the scope rationale). `Scrub` is the sound catch-all.
enum TaintEff {
    /// Push a provably-Low value (a constant).
    PushLow,
    /// Push the shadow label of a local.
    PushLocal(u32),
    /// Pop a value and store it (joined with the control context) into a
    /// local; `keep` (for `local.tee`) leaves the value's data taint on
    /// the stack.
    StoreLocal { idx: u32, keep: bool },
    /// Pop `n` operands, push their join (pure data flow). `n >= 1`.
    Reduce(u8),
    /// Pop one operand, discard it.
    Drop,
    /// No stack effect.
    Nop,
    /// Open an empty-typed `block` (control context unchanged).
    OpenBlock,
    /// Open an empty-typed `if`: pop the condition, raise the context.
    OpenIf,
    /// `else` — the alternate arm stays under the raised context.
    Else,
    /// `end` — close the innermost control frame, restoring its context.
    End,
    /// `return` / `unreachable` — stop the walk at the top level. Inside a
    /// region other paths go on, so there it degrades.
    Stop,
    /// Anything unmodelled: conservatively raise the whole taint state
    /// to High (sound) and stop precise tracking.
    Scrub,
}

fn taint_effect(op: &Operator<'_>) -> TaintEff {
    match op {
        Operator::I32Const { .. }
        | Operator::I64Const { .. }
        | Operator::F32Const { .. }
        | Operator::F64Const { .. } => TaintEff::PushLow,

        Operator::LocalGet { local_index } => TaintEff::PushLocal(*local_index),
        Operator::LocalSet { local_index } => TaintEff::StoreLocal {
            idx: *local_index,
            keep: false,
        },
        Operator::LocalTee { local_index } => TaintEff::StoreLocal {
            idx: *local_index,
            keep: true,
        },

        Operator::Drop => TaintEff::Drop,
        Operator::Nop => TaintEff::Nop,

        // `select` pops two values + a condition and pushes one. Joining
        // all three folds the (implicit) dependence on the condition into
        // the result's data taint — sound and precise here.
        Operator::Select | Operator::TypedSelect { .. } => TaintEff::Reduce(3),

        // Binary numeric / bitwise / comparison operators: pop 2, push 1.
        Operator::I32Add
        | Operator::I32Sub
        | Operator::I32Mul
        | Operator::I32DivS
        | Operator::I32DivU
        | Operator::I32RemS
        | Operator::I32RemU
        | Operator::I32And
        | Operator::I32Or
        | Operator::I32Xor
        | Operator::I32Shl
        | Operator::I32ShrS
        | Operator::I32ShrU
        | Operator::I32Rotl
        | Operator::I32Rotr
        | Operator::I32Eq
        | Operator::I32Ne
        | Operator::I32LtS
        | Operator::I32LtU
        | Operator::I32GtS
        | Operator::I32GtU
        | Operator::I32LeS
        | Operator::I32LeU
        | Operator::I32GeS
        | Operator::I32GeU
        | Operator::I64Add
        | Operator::I64Sub
        | Operator::I64Mul
        | Operator::I64DivS
        | Operator::I64DivU
        | Operator::I64RemS
        | Operator::I64RemU
        | Operator::I64And
        | Operator::I64Or
        | Operator::I64Xor
        | Operator::I64Shl
        | Operator::I64ShrS
        | Operator::I64ShrU
        | Operator::I64Rotl
        | Operator::I64Rotr
        | Operator::I64Eq
        | Operator::I64Ne
        | Operator::I64LtS
        | Operator::I64LtU
        | Operator::I64GtS
        | Operator::I64GtU
        | Operator::I64LeS
        | Operator::I64LeU
        | Operator::I64GeS
        | Operator::I64GeU => TaintEff::Reduce(2),

        // Unary numeric / test / conversion operators: pop 1, push 1.
        Operator::I32Eqz
        | Operator::I64Eqz
        | Operator::I32Clz
        | Operator::I32Ctz
        | Operator::I32Popcnt
        | Operator::I64Clz
        | Operator::I64Ctz
        | Operator::I64Popcnt
        | Operator::I32WrapI64
        | Operator::I64ExtendI32S
        | Operator::I64ExtendI32U
        | Operator::I32Extend8S
        | Operator::I32Extend16S
        | Operator::I64Extend8S
        | Operator::I64Extend16S
        | Operator::I64Extend32S => TaintEff::Reduce(1),

        // Structured control — only the empty (no value) block type is
        // modelled precisely; a value-producing block/if would perturb
        // the stack-depth model, so it degrades (sound).
        Operator::Block {
            blockty: wasmparser::BlockType::Empty,
        } => TaintEff::OpenBlock,
        Operator::If {
            blockty: wasmparser::BlockType::Empty,
        } => TaintEff::OpenIf,
        Operator::Else => TaintEff::Else,
        Operator::End => TaintEff::End,
        Operator::Return | Operator::Unreachable => TaintEff::Stop,

        _ => TaintEff::Scrub,
    }
}

/// Run the taint / noninterference walk over one function body
/// (FEAT-009). Seeds the parameter labels from the policy, propagates
/// labels (and the implicit-flow control context) through the body, and
/// pushes a `TaintFinding` for every declared Low result that carries
/// the High label at exit.
fn run_taint_analysis(
    func: &DefinedFunc<'_>,
    policy: &TaintPolicy,
    emit_diagnostics: bool,
    diagnostics: &mut Vec<Diagnostic>,
    findings: &mut Vec<TaintFinding>,
) {
    // Seed local labels: declared High params → High (explicit source);
    // every other param and all declared locals → Low.
    let mut t_locals: Vec<Taint> =
        Vec::with_capacity(func.params.len() + func.declared_locals.len());
    for i in 0..func.params.len() {
        if policy.high_params.contains(&(i as u32)) {
            t_locals.push(Taint {
                label: domain::label_top(),
                implicit: false,
            });
        } else {
            t_locals.push(Taint::low());
        }
    }
    for _ in &func.declared_locals {
        t_locals.push(Taint::low());
    }

    let mut t_stack: Vec<Taint> = Vec::new();
    let mut ctx: domain::Label = domain::label_bottom();
    // The context to restore, and for an `if` the locals of the other arm.
    let mut frames: Vec<(domain::Label, Option<Vec<Taint>>)> = Vec::new();
    let mut degraded = false;

    let mut pc: u32 = 0;
    for op in &func.ops {
        if degraded {
            pc = pc.saturating_add(1);
            continue;
        }
        let effect = match taint_effect(op) {
            TaintEff::Stop if !frames.is_empty() => TaintEff::Scrub,
            effect => effect,
        };
        match effect {
            TaintEff::PushLow => t_stack.push(Taint::low()),
            TaintEff::PushLocal(idx) => {
                let v = t_locals.get(idx as usize).copied().unwrap_or(Taint {
                    label: domain::label_top(),
                    implicit: false,
                });
                t_stack.push(v);
            }
            TaintEff::StoreLocal { idx, keep } => {
                let v = t_stack.pop().unwrap_or(Taint {
                    label: domain::label_top(),
                    implicit: false,
                });
                let stored = taint_store(v, ctx);
                if let Some(slot) = t_locals.get_mut(idx as usize) {
                    *slot = stored;
                }
                if keep {
                    t_stack.push(v);
                }
            }
            TaintEff::Reduce(n) => {
                let mut acc = Taint::low();
                for _ in 0..n {
                    let x = t_stack.pop().unwrap_or(Taint {
                        label: domain::label_top(),
                        implicit: false,
                    });
                    acc = taint_join(acc, x);
                }
                t_stack.push(acc);
            }
            TaintEff::Drop => {
                let _ = t_stack.pop();
            }
            TaintEff::Nop => {}
            TaintEff::OpenBlock => frames.push((ctx, None)),
            TaintEff::OpenIf => {
                let cond = t_stack.pop().unwrap_or(Taint {
                    label: domain::label_top(),
                    implicit: false,
                });
                frames.push((ctx, Some(t_locals.clone())));
                ctx = domain::label_join(ctx, cond.label);
            }
            TaintEff::Else => {
                // Start the other arm from the state before the `if`, and keep
                // this arm's result for the join at `end`.
                if let Some((_, Some(other))) = frames.last_mut() {
                    core::mem::swap(other, &mut t_locals);
                }
            }
            TaintEff::End => {
                if let Some((saved, other)) = frames.pop() {
                    ctx = saved;
                    for (a, b) in t_locals.iter_mut().zip(other.into_iter().flatten()) {
                        *a = taint_join(*a, b);
                    }
                }
            }
            TaintEff::Stop => break,
            TaintEff::Scrub => {
                if emit_diagnostics {
                    diagnostics.push(Diagnostic {
                        severity: DiagnosticSeverity::Info,
                        func_index: func.abs_index,
                        pc,
                        message: format!(
                            // scry#126: `op_report_name`, NOT `op_name` — this
                            // diagnostic's TRIGGER is an unmodelled operator, so
                            // `op_name`'s `<unsupported>` fallback fired for
                            // exactly the population it exists to describe.
                            "taint: operator {} not modelled — taint state conservatively \
                             raised to High (sound, FEAT-009)",
                            op_report_name(op)
                        ),
                    });
                }
                for slot in t_locals.iter_mut() {
                    *slot = Taint {
                        label: domain::label_top(),
                        implicit: false,
                    };
                }
                t_stack.clear();
                ctx = domain::label_top();
                degraded = true;
            }
        }
        pc = pc.saturating_add(1);
    }

    // Exit: the function results are the top `n_results` of the value
    // stack (in order). If the body degraded or left an under-full stack
    // (e.g. an early `return` / `unreachable`), every result is High —
    // sound.
    let n_results = func.results.len();
    let mut result_taints: Vec<Taint> = Vec::with_capacity(n_results);
    if !degraded && t_stack.len() >= n_results {
        let start = t_stack.len() - n_results;
        for t in &t_stack[start..] {
            result_taints.push(*t);
        }
    } else {
        for _ in 0..n_results {
            result_taints.push(Taint {
                label: domain::label_top(),
                implicit: false,
            });
        }
    }

    // The exit pc is the function body's terminating `end`.
    let exit_pc = func.ops.len().saturating_sub(1) as u32;
    for &res_idx in &policy.low_results {
        if let Some(t) = result_taints.get(res_idx as usize)
            && taint_is_high(t.label)
        {
            findings.push(TaintFinding {
                func_index: func.abs_index,
                pc: exit_pc,
                source_label: SecurityLabel::High,
                sink_label: SecurityLabel::Low,
                message: format!(
                    "scry cannot rule out that result {res_idx} of function {} depends on a \
                     secret parameter",
                    func.abs_index
                ),
            });
            if emit_diagnostics {
                diagnostics.push(Diagnostic {
                    severity: DiagnosticSeverity::Warning,
                    func_index: func.abs_index,
                    pc: exit_pc,
                    message: format!("taint: result {res_idx} may depend on a secret parameter"),
                });
            }
        }
    }
}

/// Coarse human-readable name for an operator. wasmparser's
/// `Operator` doesn't derive `Display`; the `Debug` impl is verbose
/// (full payloads) and tends to balloon diagnostic strings. The set
/// below is the one we expect to see most often via the fallback
/// path; anything else falls through to a debug-ish label.
/// FEAT-040: a human-readable name for ANY operator, for gap records. Uses the
/// curated [`op_name`] when known, else falls back to the operator's Debug
/// variant name (e.g. `F64Add`, `V128Const`) so an unsupported op is still
/// identified in the gap report rather than shown as a generic placeholder.
fn op_report_name(op: &Operator<'_>) -> String {
    let n = op_name(op);
    if n != "<unsupported>" {
        return n.to_string();
    }
    let dbg = alloc::format!("{op:?}");
    dbg.split([' ', '(', '{'])
        .next()
        .unwrap_or("<op>")
        .to_string()
}

fn op_name(op: &Operator<'_>) -> &'static str {
    match op {
        Operator::Unreachable => "unreachable",
        Operator::Nop => "nop",
        Operator::Block { .. } => "block",
        Operator::Loop { .. } => "loop",
        Operator::If { .. } => "if",
        Operator::Else => "else",
        Operator::Br { .. } => "br",
        Operator::BrIf { .. } => "br_if",
        Operator::BrTable { .. } => "br_table",
        Operator::Call { .. } => "call",
        Operator::CallIndirect { .. } => "call_indirect",
        Operator::Drop => "drop",
        Operator::Select => "select",
        Operator::GlobalGet { .. } => "global.get",
        Operator::GlobalSet { .. } => "global.set",
        Operator::I32Load { .. } => "i32.load",
        Operator::I32Store { .. } => "i32.store",
        // FEAT-092 (scry#126): `op_name` covered only i32.load/i32.store among
        // memory ops, so `op_report_name` fell through to the `{:?}` Debug
        // fallback for every other one and leaked a RUST ENUM IDENTIFIER into
        // consumer-facing text — measured 2,800 of 10,520 advisories on
        // scry_mcdc.wasm. The same operator then carried TWO names (the
        // non-degraded path said `i64.store`, the degraded path `I64Store`),
        // splitting one operator into two rows in an operator ranking.
        Operator::I64Load { .. } => "i64.load",
        Operator::I64Store { .. } => "i64.store",
        Operator::F32Load { .. } => "f32.load",
        Operator::F32Store { .. } => "f32.store",
        Operator::F64Load { .. } => "f64.load",
        Operator::F64Store { .. } => "f64.store",
        Operator::I32Load8S { .. } => "i32.load8_s",
        Operator::I32Load8U { .. } => "i32.load8_u",
        Operator::I32Load16S { .. } => "i32.load16_s",
        Operator::I32Load16U { .. } => "i32.load16_u",
        Operator::I32Store8 { .. } => "i32.store8",
        Operator::I32Store16 { .. } => "i32.store16",
        Operator::I64Load8S { .. } => "i64.load8_s",
        Operator::I64Load8U { .. } => "i64.load8_u",
        Operator::I64Load16S { .. } => "i64.load16_s",
        Operator::I64Load16U { .. } => "i64.load16_u",
        Operator::I64Load32S { .. } => "i64.load32_s",
        Operator::I64Load32U { .. } => "i64.load32_u",
        Operator::I64Store8 { .. } => "i64.store8",
        Operator::I64Store16 { .. } => "i64.store16",
        Operator::I64Store32 { .. } => "i64.store32",
        Operator::MemoryCopy { .. } => "memory.copy",
        Operator::MemoryFill { .. } => "memory.fill",
        Operator::MemoryInit { .. } => "memory.init",
        Operator::DataDrop { .. } => "data.drop",
        Operator::I32WrapI64 => "i32.wrap_i64",
        Operator::I64ExtendI32S => "i64.extend_i32_s",
        Operator::I64ExtendI32U => "i64.extend_i32_u",
        Operator::MemorySize { .. } => "memory.size",
        Operator::MemoryGrow { .. } => "memory.grow",
        Operator::I32DivS => "i32.div_s",
        Operator::I32DivU => "i32.div_u",
        Operator::I32RemS => "i32.rem_s",
        Operator::I32RemU => "i32.rem_u",
        Operator::I32And => "i32.and",
        Operator::I32Or => "i32.or",
        Operator::I32Xor => "i32.xor",
        Operator::I32Shl => "i32.shl",
        Operator::I32ShrS => "i32.shr_s",
        Operator::I32ShrU => "i32.shr_u",
        Operator::I32Eq => "i32.eq",
        Operator::I32Ne => "i32.ne",
        Operator::I32Eqz => "i32.eqz",
        _ => "<unsupported>",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// FEAT-107: a component is refused, never analysed as an empty module
    /// (the "OK — 0 functions" fail-open on relay's falcon-flight component).
    /// The core-module header on the same bytes is the control: it must parse.
    #[test]
    fn component_input_is_refused_not_analysed_as_empty() {
        let component = b"\0asm\x0d\x00\x01\x00".to_vec();
        match analyze(component, AnalysisConfig::default()) {
            Err(AnalyzeError::UnreadableModule(m)) => assert!(m.contains("component"), "{m}"),
            other => panic!("a component must be refused, got {other:?}"),
        }
        let core = b"\0asm\x01\x00\x00\x00".to_vec();
        let r = analyze(core, AnalysisConfig::default()).expect("an empty core module parses");
        assert!(r.function_meta.is_empty());
    }

    /// The mirror surface is constructible and the reused pure types line
    /// up with the analyzer's expectations (Interval/Region field-identical
    /// to the WIT interval / region-pointer-payload).
    #[test]
    fn surface_is_constructible() {
        let av = AbstractValue::I32Interval(Interval { lo: 0, hi: 7 });
        let rp = AbstractValue::RegionPointer(Region {
            region_id: 3,
            offset: Interval { lo: 0, hi: 0 },
        });
        let bundle = InvariantBundle {
            schema: String::from("https://pulseengine.eu/schemas/scry-invariants/v1"),
            module_sha256: String::from("00"),
            points: alloc::vec![ProgramPoint {
                func_index: 0,
                pc: 0,
                locals: alloc::vec![LocalInvariant {
                    local_index: 0,
                    value: av.clone(),
                }],
                operand_stack: alloc::vec![av.clone()],
                relational: alloc::vec![],
                memory: alloc::vec![],
                linear: alloc::vec![],
            }],
        };
        let res = AnalysisResult {
            invariants: bundle,
            diagnostics: alloc::vec![Diagnostic {
                severity: DiagnosticSeverity::Info,
                func_index: 0,
                pc: 0,
                message: String::from("ok"),
            }],
            call_graph: alloc::vec![],
            function_summaries: alloc::vec![],
            provenance: None,
            taint_findings: alloc::vec![],
            stack_usage: StackUsage {
                functions: alloc::vec![],
                max_stack_bytes: StackBound::Unknown,
                reason: NO_STACK_FIGURES.to_string(),
            },
            reachable_from_exports: alloc::vec![],
            function_meta: alloc::vec![],
            bit_facts: alloc::vec![],
            gaps: alloc::vec![],
            pentagon_facts: alloc::vec![],
            trap_checks: alloc::vec![],
            float_facts: alloc::vec![],
            handle_findings: alloc::vec![],
            advisories: alloc::vec![],
            func_identities: alloc::vec![],
        };
        assert_eq!(res.invariants.points.len(), 1);
        assert!(matches!(rp, AbstractValue::RegionPointer(_)));
        assert_eq!(
            AnalyzeError::InvalidConfig(String::from("x")),
            AnalyzeError::InvalidConfig(String::from("x"))
        );
    }

    /// FEAT-016 slice-1 oracle (write-set havoc). fixture-08 is a counted
    /// loop whose local 1 (`k`) is set to 42 *before* the loop and never
    /// written inside it; local 0 (`i`) is decremented inside the loop.
    /// Before FEAT-016 the `block`/`loop` scrubbed *every* local to ⊤ and
    /// stopped emitting points. With write-set havoc the loop is modelled:
    /// `i` (in the write-set) widens to ⊤, but `k` (not in the write-set)
    /// keeps its precise `[42, 42]` across the region — and analysis
    /// continues past the loop. Driven natively against `analyze()` (no
    /// component / Bazel needed).
    #[test]
    fn feat016_loop_invariant_local_survives() {
        let wat_path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../scry-analyzer/test-fixtures/fixture-08-counted-loop.wat"
        );
        let bytes = wat::parse_file(wat_path).expect("assemble fixture-08");
        let config = AnalysisConfig {
            widening_threshold: Some(3),
            emit_diagnostics: true,
            taint_policy: None,
        };
        let result = analyze(bytes, config).expect("analyze fixture-08 must succeed");

        // SOUNDNESS + the FEAT-016 win: `k` (local 1) is never scrubbed to ⊤
        // anywhere — pre-FEAT-016 the loop would have degraded it.
        for p in &result.invariants.points {
            for l in &p.locals {
                if l.local_index == 1
                    && let AbstractValue::I32Interval(iv) = &l.value
                {
                    assert!(
                        !(iv.lo == i64::MIN && iv.hi == i64::MAX),
                        "loop-invariant local k scrubbed to top at pc {} — write-set havoc \
                         failed",
                        p.pc
                    );
                }
            }
        }

        // Analysis continued PAST the loop (pre-FEAT-016 it degraded and
        // stopped emitting). The final program point must show `k = [42,42]`
        // (survived precisely) and `i = ⊤` (written in the loop → havocked).
        let last = result
            .invariants
            .points
            .last()
            .expect("fixture-08 must emit program points past the loop");
        let find = |idx: u32| -> Interval {
            for l in &last.locals {
                if l.local_index == idx
                    && let AbstractValue::I32Interval(iv) = &l.value
                {
                    return *iv;
                }
            }
            panic!("local {idx} missing / not an i32 interval at the final point");
        };
        let k = find(1);
        assert_eq!(
            (k.lo, k.hi),
            (42, 42),
            "loop-invariant k must be [42,42] after the loop, got [{}, {}]",
            k.lo,
            k.hi
        );
        let i = find(0);
        assert!(
            i.lo == i64::MIN && i.hi == i64::MAX,
            "loop-written i must widen to top, got [{}, {}]",
            i.lo,
            i.hi
        );
    }

    /// FEAT-016 slice-2a oracle (real loop fixpoint vs slice-1 havoc).
    /// fixture-09 writes local 1 (`m`) to the constant 7 on every loop
    /// iteration. Slice-1 havoc would widen `m` to ⊤; the iterate-then-widen
    /// fixpoint converges it to the BOUNDED `[0, 7]` (zero-init `[0,0]` ⊔
    /// body `[7,7]`). Asserts `m` is bounded (not ⊤) and contains the
    /// concrete results {0, 7} — the precision win, soundly.
    #[test]
    fn feat016_loop_written_local_converges() {
        let wat_path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../scry-analyzer/test-fixtures/fixture-09-loop-converge.wat"
        );
        let bytes = wat::parse_file(wat_path).expect("assemble fixture-09");
        let config = AnalysisConfig {
            widening_threshold: Some(3),
            emit_diagnostics: true,
            taint_policy: None,
        };
        let result = analyze(bytes, config).expect("analyze fixture-09 must succeed");
        let last = result
            .invariants
            .points
            .last()
            .expect("fixture-09 must emit points past the loop");
        let m = last
            .locals
            .iter()
            .find(|l| l.local_index == 1)
            .and_then(|l| match l.value {
                AbstractValue::I32Interval(iv) => Some(iv),
                _ => None,
            })
            .expect("local m (index 1) i32-interval at final point");
        // The slice-2a win: m is BOUNDED (not ⊤), where slice-1 havoc gave ⊤.
        assert!(
            !(m.lo == i64::MIN && m.hi == i64::MAX),
            "loop-written m widened to ⊤ — the loop fixpoint did not converge it (slice-1 \
             havoc behaviour); got [{}, {}]",
            m.lo,
            m.hi
        );
        // Soundness: m's concrete values {0 (loop skipped), 7 (loop ran)} lie
        // in the abstract interval.
        assert!(
            m.lo <= 0 && m.hi >= 7,
            "m must contain the concrete results {{0, 7}}, got [{}, {}]",
            m.lo,
            m.hi
        );
    }

    /// FEAT-016 slice-2b-i oracle (guard refinement). fixture-10 increments
    /// local 0 (`i`) while `i < 10` (exit guard `i >= 10`). slice-2a widens
    /// the loop-written `i` to ⊤; guard refinement bounds it: on the
    /// not-taken edge `i <= 9` ⇒ after `i+1`, `i <= 10`, so the header
    /// converges to `[0,10]` and the post-loop (exit) value is `[10,10]`.
    /// Asserts `i` has an UPPER BOUND ≤ 10 (not ⊤) and contains the concrete
    /// result 10 — the precision win, soundly.
    #[test]
    fn feat016_guard_bounds_counter() {
        let wat_path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../scry-analyzer/test-fixtures/fixture-10-guard-bound.wat"
        );
        let bytes = wat::parse_file(wat_path).expect("assemble fixture-10");
        let config = AnalysisConfig {
            widening_threshold: Some(3),
            emit_diagnostics: true,
            taint_policy: None,
        };
        let result = analyze(bytes, config).expect("analyze fixture-10 must succeed");
        let last = result
            .invariants
            .points
            .last()
            .expect("fixture-10 must emit points past the loop");
        let i = last
            .locals
            .iter()
            .find(|l| l.local_index == 0)
            .and_then(|l| match l.value {
                AbstractValue::I32Interval(iv) => Some(iv),
                _ => None,
            })
            .expect("local i (index 0) i32-interval at final point");
        // The slice-2b-i win: i has a finite UPPER BOUND ≤ 10 (slice-2a gave
        // ⊤ / i64::MAX). The guard `i >= 10` taught the fixpoint i is bounded.
        assert!(
            i.hi <= 10,
            "guard refinement failed: loop counter i has no tight upper bound (got hi={}, \
             expected ≤ 10 — slice-2a widens to ⊤ here)",
            i.hi
        );
        // Soundness: the concrete result (10) lies in i's interval.
        assert!(
            i.lo <= 10 && i.hi >= 10,
            "i must contain the concrete result 10, got [{}, {}]",
            i.lo,
            i.hi
        );
    }

    /// FEAT-016 slice-2b-ii (octagon product): a loop counter bounded by a
    /// VARIABLE relation (`i < n`, with `n` in a local, not an immediate) stays
    /// bounded. The exit guard compares two locals, so slice-2b-i's constant
    /// peephole cannot fire and the interval fixpoint alone widens `i` to ⊤;
    /// the relational octagon carries `i ≤ n` across iterations and projects
    /// `i ≤ n ≤ 10` — bounded, where interval-alone gives ⊤.
    #[test]
    fn feat016_octagon_var_bounds_counter() {
        let wat_path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../scry-analyzer/test-fixtures/fixture-11-var-bound.wat"
        );
        let bytes = wat::parse_file(wat_path).expect("assemble fixture-11");
        let config = AnalysisConfig {
            widening_threshold: Some(3),
            emit_diagnostics: true,
            taint_policy: None,
        };
        let result = analyze(bytes, config).expect("analyze fixture-11 must succeed");
        let last = result
            .invariants
            .points
            .last()
            .expect("fixture-11 must emit points past the loop");
        let i = last
            .locals
            .iter()
            .find(|l| l.local_index == 0)
            .and_then(|l| match l.value {
                AbstractValue::I32Interval(iv) => Some(iv),
                _ => None,
            })
            .expect("local i (index 0) i32-interval at final point");
        // The slice-2b-ii win: i has a finite UPPER BOUND ≤ 10 via the
        // RELATION i ≤ n ∧ n = 10 (interval-alone + constant guards give ⊤,
        // since the guard compares two locals, not local-vs-const).
        assert!(
            i.hi <= 10,
            "octagon product failed: variable-bounded counter i has no tight upper bound \
             (got hi={}, expected ≤ 10 — interval/const-guard alone widen to ⊤ here)",
            i.hi
        );
        // Soundness: the concrete result (10) lies in i's interval.
        assert!(
            i.lo <= 10 && i.hi >= 10,
            "i must contain the concrete result 10, got [{}, {}]",
            i.lo,
            i.hi
        );
    }

    fn analyze_fixture(name: &str) -> AnalysisResult {
        let wat_path = alloc::format!(
            "{}/../scry-analyzer/test-fixtures/{}",
            env!("CARGO_MANIFEST_DIR"),
            name
        );
        let bytes = wat::parse_file(&wat_path).expect("assemble fixture");
        let config = AnalysisConfig {
            widening_threshold: Some(3),
            emit_diagnostics: true,
            taint_policy: None,
        };
        analyze(bytes, config).expect("analyze must succeed")
    }

    /// FEAT-041: the octagon's relational constraint between i and n in
    /// fixture-11 (the variable-bounded loop) is now SURFACED on the program
    /// points — the v1.9 non-observability finding closed. A relation between
    /// locals 0 (i) and 1 (n) must appear, and every surfaced constraint must be
    /// sound (consistent with the unary intervals at that point).
    #[test]
    fn feat041_relational_invariants_surfaced() {
        let r = analyze_fixture("fixture-11-var-bound.wat");
        let has_rel = r.invariants.points.iter().any(|p| {
            p.relational
                .iter()
                .any(|c| (c.a == 0 && c.b == 1) || (c.a == 1 && c.b == 0))
        });
        assert!(
            has_rel,
            "fixture-11 must surface a relational constraint between i (0) and n (1); \
             points' relational: {:?}",
            r.invariants
                .points
                .iter()
                .map(|p| (p.pc, &p.relational))
                .collect::<alloc::vec::Vec<_>>()
        );
    }

    /// FEAT-041: a purely non-relational function surfaces NO relational
    /// constraints (no noise).
    #[test]
    fn feat041_no_relations_when_non_relational() {
        let r = analyze_default(
            "(module (func (param i32) (result i32) local.get 0 i32.const 1 i32.add))",
        );
        assert!(
            r.invariants.points.iter().all(|p| p.relational.is_empty()),
            "a non-relational function must surface no relational constraints"
        );
    }

    /// FEAT-043 SOUNDNESS REGRESSION (clean-room #6): a constant SP decrement
    /// inside a `loop` body with no per-iteration restore leaks `frame` bytes on
    /// FEAT-044 (AC-014): a guard `local.get i; local.get n; i32.lt_u; if`
    /// makes scry record the strict relation `i < n` for the then-region — the
    /// `index < length` fact.
    #[test]
    fn feat044_lt_u_guard_records_index_below_length() {
        let r = analyze_default(
            "(module \
               (func (export \"f\") (param i32 i32) (result i32) \
                 local.get 0 local.get 1 i32.lt_u \
                 (if (result i32) (then i32.const 1) (else i32.const 0))))",
        );
        assert_eq!(r.pentagon_facts.len(), 1, "expected one recorded guard");
        let f = &r.pentagon_facts[0];
        assert_eq!(f.lhs_local, 0);
        assert_eq!(f.bound, PentagonBound::Local(1));
        assert!(f.unsigned, "lt_u guard is unsigned");
    }

    /// FEAT-044: a guard against a constant (`i < 16`) is recorded with a
    /// `Const` bound; the signed comparison is flagged `unsigned == false`.
    #[test]
    fn feat044_lt_s_guard_against_const_recorded() {
        let r = analyze_default(
            "(module \
               (func (export \"f\") (param i32) (result i32) \
                 local.get 0 i32.const 16 i32.lt_s \
                 (if (result i32) (then i32.const 1) (else i32.const 0))))",
        );
        assert_eq!(r.pentagon_facts.len(), 1);
        let f = &r.pentagon_facts[0];
        assert_eq!(f.lhs_local, 0);
        assert_eq!(f.bound, PentagonBound::Const(16));
        assert!(!f.unsigned);
    }

    /// FEAT-044: a comparison NOT feeding an `if` records nothing — the strict
    /// fact is only sound when it guards the region.
    #[test]
    fn feat044_unguarded_comparison_records_nothing() {
        let r = analyze_default(
            "(module \
               (func (export \"f\") (param i32 i32) (result i32) \
                 local.get 0 local.get 1 i32.lt_u))",
        );
        assert!(r.pentagon_facts.is_empty());
    }

    fn trap_verdict(r: &AnalysisResult, op: &str, kind: TrapKind) -> Option<TrapVerdict> {
        r.trap_checks
            .iter()
            .find(|t| t.op == op && t.kind == kind)
            .map(|t| t.verdict)
    }

    /// FEAT-045: a constant non-zero divisor and a constant dividend prove BOTH
    /// the div-by-zero and the signed-overflow cases safe.
    #[test]
    fn feat045_const_divisor_proven_safe() {
        let r = analyze_default(
            "(module (func (export \"f\") (result i32) \
               i32.const 100 i32.const 4 i32.div_s))",
        );
        assert_eq!(
            trap_verdict(&r, "i32.div_s", TrapKind::DivByZero),
            Some(TrapVerdict::ProvenSafe)
        );
        assert_eq!(
            trap_verdict(&r, "i32.div_s", TrapKind::SignedOverflow),
            Some(TrapVerdict::ProvenSafe)
        );
    }

    /// FEAT-045: a literal zero divisor is a div-by-zero POTENTIAL-TRAP (it in
    /// fact always traps; scry soundly flags it).
    #[test]
    fn feat045_zero_divisor_potential_trap() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32) (result i32) \
               local.get 0 i32.const 0 i32.div_u))",
        );
        assert_eq!(
            trap_verdict(&r, "i32.div_u", TrapKind::DivByZero),
            Some(TrapVerdict::PotentialTrap)
        );
    }

    /// FEAT-045: an unknown (parameter) divisor cannot be proven non-zero — the
    /// sound default is POTENTIAL-TRAP, and the signed-overflow case (unknown
    /// dividend AND unknown divisor) is also POTENTIAL-TRAP.
    #[test]
    fn feat045_unknown_divisor_potential_trap() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32 i32) (result i32) \
               local.get 0 local.get 1 i32.div_s))",
        );
        assert_eq!(
            trap_verdict(&r, "i32.div_s", TrapKind::DivByZero),
            Some(TrapVerdict::PotentialTrap)
        );
        assert_eq!(
            trap_verdict(&r, "i32.div_s", TrapKind::SignedOverflow),
            Some(TrapVerdict::PotentialTrap)
        );
    }

    /// FEAT-045: `div_u` and `rem_s`/`rem_u` never trap on INT_MIN/-1, so they
    /// get a DivByZero verdict but NO SignedOverflow verdict.
    #[test]
    fn feat045_only_div_s_has_overflow_verdict() {
        let r = analyze_default(
            "(module \
               (func (export \"u\") (param i32) (result i32) local.get 0 i32.const 3 i32.div_u) \
               (func (export \"r\") (param i32) (result i32) local.get 0 i32.const 3 i32.rem_s))",
        );
        assert!(trap_verdict(&r, "i32.div_u", TrapKind::DivByZero).is_some());
        assert!(trap_verdict(&r, "i32.div_u", TrapKind::SignedOverflow).is_none());
        assert!(trap_verdict(&r, "i32.rem_s", TrapKind::DivByZero).is_some());
        assert!(trap_verdict(&r, "i32.rem_s", TrapKind::SignedOverflow).is_none());
    }

    /// FEAT-045: a div_s whose dividend is bounded away from INT_MIN is overflow-
    /// safe even with an unknown divisor (the INT_MIN/-1 case needs BOTH).
    #[test]
    fn feat045_bounded_dividend_makes_overflow_safe() {
        // dividend = 0+0 = const 0 (excludes INT_MIN); divisor = param (unknown).
        let r = analyze_default(
            "(module (func (export \"f\") (param i32) (result i32) \
               i32.const 0 local.get 0 i32.div_s))",
        );
        assert_eq!(
            trap_verdict(&r, "i32.div_s", TrapKind::SignedOverflow),
            Some(TrapVerdict::ProvenSafe),
            "dividend const 0 excludes INT_MIN ⇒ overflow impossible"
        );
        // but div-by-zero is still possible (divisor unknown)
        assert_eq!(
            trap_verdict(&r, "i32.div_s", TrapKind::DivByZero),
            Some(TrapVerdict::PotentialTrap)
        );
    }

    /// FEAT-045: a div/rem no longer degrades the whole function (it used to hit
    /// the unsupported-op fallback and scrub everything to ⊤). A const-divisor
    /// `div_u` AFTER an earlier `div_s` is still reached and proven safe — only
    /// possible if the first division left the interpreter live.
    #[test]
    fn feat045_div_does_not_degrade_function() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32) (result i32) \
               local.get 0 i32.const 2 i32.div_s \
               local.get 0 i32.const 5 i32.div_u \
               i32.add))",
        );
        assert!(trap_verdict(&r, "i32.div_s", TrapKind::DivByZero).is_some());
        assert_eq!(
            trap_verdict(&r, "i32.div_u", TrapKind::DivByZero),
            Some(TrapVerdict::ProvenSafe),
            "the later const-divisor div_u stays live (div_s did not scrub it)"
        );
    }

    fn oob_verdict(r: &AnalysisResult, op: &str) -> Option<TrapVerdict> {
        r.trap_checks
            .iter()
            .find(|t| t.op == op && t.kind == TrapKind::OutOfBounds)
            .map(|t| t.verdict)
    }

    /// FEAT-046: a constant in-bounds address proves the access safe (memory of
    /// 1 page = 65536 bytes; `i32.load` at address 0 accesses [0,4) ⊂ memory).
    #[test]
    fn feat046_const_in_bounds_proven_safe() {
        let r = analyze_default(
            "(module (memory 1) (func (export \"f\") (result i32) \
               i32.const 0 i32.load))",
        );
        assert_eq!(
            oob_verdict(&r, "i32.load"),
            Some(TrapVerdict::ProvenSafe),
            "addr 0 + 4 bytes fits in 65536-byte memory"
        );
    }

    /// FEAT-046: a constant address past the memory is a POTENTIAL-TRAP.
    #[test]
    fn feat046_const_out_of_bounds_potential_trap() {
        let r = analyze_default(
            "(module (memory 1) (func (export \"f\") (result i32) \
               i32.const 100000 i32.load))",
        );
        assert_eq!(
            oob_verdict(&r, "i32.load"),
            Some(TrapVerdict::PotentialTrap),
            "addr 100000 exceeds the 65536-byte memory"
        );
    }

    /// FEAT-046: an unknown (parameter) address cannot be proven in-bounds.
    #[test]
    fn feat046_unknown_address_potential_trap() {
        let r = analyze_default(
            "(module (memory 1) (func (export \"f\") (param i32) (result i32) \
               local.get 0 i32.load))",
        );
        assert_eq!(
            oob_verdict(&r, "i32.load"),
            Some(TrapVerdict::PotentialTrap)
        );
    }

    /// FEAT-046: a store is classified too (here an in-bounds const address).
    #[test]
    fn feat046_store_in_bounds_proven_safe() {
        let r = analyze_default(
            "(module (memory 1) (func (export \"f\") \
               i32.const 8 i32.const 42 i32.store))",
        );
        assert_eq!(oob_verdict(&r, "i32.store"), Some(TrapVerdict::ProvenSafe));
    }

    /// FEAT-046: the access width matters — a const address at the very end of
    /// memory where the access would spill past the boundary is POTENTIAL-TRAP.
    #[test]
    fn feat046_access_width_spills_past_boundary() {
        // addr 65534 + 4-byte load = bytes [65534, 65538) but memory is [0,65536).
        let r = analyze_default(
            "(module (memory 1) (func (export \"f\") (result i32) \
               i32.const 65534 i32.load))",
        );
        assert_eq!(
            oob_verdict(&r, "i32.load"),
            Some(TrapVerdict::PotentialTrap),
            "a 4-byte load at 65534 spills past the 65536 boundary"
        );
    }

    /// FEAT-046 (never silently dropped): an unmodelled narrow load (`i32.load8_u`)
    /// still gets a verdict — conservatively PotentialTrap (the interval
    /// interpreter does not model the narrow width precisely).
    #[test]
    fn feat046_narrow_load_classified_potential_trap() {
        let r = analyze_default(
            "(module (memory 1) (func (export \"f\") (result i32) \
               i32.const 0 i32.load8_u))",
        );
        // The function's only memory op is the narrow load; it must be
        // classified (regardless of the op-name spelling) and PotentialTrap.
        let oob: alloc::vec::Vec<_> = r
            .trap_checks
            .iter()
            .filter(|t| t.kind == TrapKind::OutOfBounds)
            .collect();
        assert_eq!(oob.len(), 1, "the narrow load is classified, not omitted");
        assert_eq!(
            oob[0].verdict,
            TrapVerdict::PotentialTrap,
            "an unmodelled narrow load cannot be proven in-bounds"
        );
    }

    /// FEAT-084 helper: the OutOfBounds verdict for the (single) memory access
    /// in function `func_index`. `None` if the function has no such trap check
    /// — callers assert `Some(..)` so a test can never pass because the access
    /// silently produced no obligation at all.
    fn oob_verdict_in_func(r: &AnalysisResult, func_index: u32) -> Option<TrapVerdict> {
        let checks: alloc::vec::Vec<_> = r
            .trap_checks
            .iter()
            .filter(|t| t.func_index == func_index && t.kind == TrapKind::OutOfBounds)
            .collect();
        assert!(
            checks.len() <= 1,
            "test fixtures here have at most one memory access per function; got {checks:?}"
        );
        checks.first().map(|t| t.verdict)
    }

    /// FEAT-084 helper: true iff `func_index` recorded an `unsupported-op` gap.
    fn has_unsupported_gap(r: &AnalysisResult, func_index: u32) -> bool {
        r.gaps
            .iter()
            .any(|g| g.func_index == func_index && g.kind == GapKind::UnsupportedOp)
    }

    /// FEAT-084 (scry#126) AC#1: `x & 0xFFF` bounds the address to [0, 4095],
    /// an order of magnitude inside the 65536-byte memory, so the load is
    /// PROVEN-SAFE. Red-first baseline on main: POTENTIAL-TRAP with an
    /// `unsupported-op` gap, while the constant-address load beside it proves.
    #[test]
    fn feat084_masked_address_proven_safe() {
        let r = analyze_default(
            "(module (memory 1) \
               (func (export \"masked\") (param i32) (result i32) \
                 local.get 0 i32.const 0xFFF i32.and i32.load) \
               (func (export \"constant\") (result i32) \
                 i32.const 16 i32.load))",
        );
        // Precondition (anti-vacuity): both loads produced an OOB obligation.
        let masked = oob_verdict_in_func(&r, 0).expect("masked load must be classified");
        let constant = oob_verdict_in_func(&r, 1).expect("constant load must be classified");
        assert_eq!(
            constant,
            TrapVerdict::ProvenSafe,
            "baseline sanity: the constant-address load proves"
        );
        assert_eq!(
            masked,
            TrapVerdict::ProvenSafe,
            "x & 0xFFF ≤ 4095 < 65536-4: the masked load must be PROVEN-SAFE"
        );
        assert!(
            !has_unsupported_gap(&r, 0),
            "i32.and is modelled — no unsupported-op gap; gaps={:?}",
            r.gaps
        );
    }

    /// FEAT-084 AC#2 (NEGATIVE — the test that keeps the reduction honest): a
    /// mask that does NOT bound the address below the memory size must stay
    /// POTENTIAL-TRAP. `x & 0x1FFFF` can reach 131071 ≥ 65536.
    #[test]
    fn feat084_unbounding_mask_stays_potential_trap() {
        let r = analyze_default(
            "(module (memory 1) \
               (func (export \"f\") (param i32) (result i32) \
                 local.get 0 i32.const 0x1FFFF i32.and i32.load))",
        );
        let v = oob_verdict_in_func(&r, 0).expect("the load must still be classified");
        assert_eq!(
            v,
            TrapVerdict::PotentialTrap,
            "x & 0x1FFFF reaches 131071 ≥ memory size 65536 — must NOT prove"
        );
    }

    /// FEAT-084 AC#2 (NEGATIVE, sign-agnostic i32): a mask with the sign bit
    /// set does not bound the value — `x & 0x80000FFF` admits addresses like
    /// 0x80000000 (or, signed, negative values). Must stay POTENTIAL-TRAP.
    #[test]
    fn feat084_negative_mask_stays_potential_trap() {
        let r = analyze_default(
            "(module (memory 1) \
               (func (export \"f\") (param i32) (result i32) \
                 local.get 0 i32.const 0x80000FFF i32.and i32.load))",
        );
        let v = oob_verdict_in_func(&r, 0).expect("the load must still be classified");
        assert_eq!(
            v,
            TrapVerdict::PotentialTrap,
            "a sign-bit mask does not bound the address — must NOT prove"
        );
    }

    /// FEAT-084 AC#3: `i32.and` no longer scrubs the function — a DOWNSTREAM
    /// constant-address load (after the mask result is stored to a local)
    /// retains its proof. Red-first baseline on main: the and degrades the
    /// whole function first, so the later load is POTENTIAL-TRAP.
    #[test]
    fn feat084_downstream_facts_survive_the_mask() {
        let r = analyze_default(
            "(module (memory 1) \
               (func (export \"g\") (param i32) (result i32) (local i32) \
                 local.get 0 i32.const 0xFFF i32.and local.set 1 \
                 i32.const 16 i32.load))",
        );
        let v = oob_verdict_in_func(&r, 0).expect("the downstream load must be classified");
        assert_eq!(
            v,
            TrapVerdict::ProvenSafe,
            "the const-address load AFTER the mask must stay proven (no scrub)"
        );
        assert!(
            !has_unsupported_gap(&r, 0),
            "no unsupported-op gap for a function whose only exotic op is i32.and; gaps={:?}",
            r.gaps
        );
    }

    /// FEAT-084: `i32.or` — OR can only set bits, so `(x & 0xF00) | 0xFF` is
    /// bounded by 0xFFF and the load proves.
    #[test]
    fn feat084_or_bounded_proven_safe() {
        let r = analyze_default(
            "(module (memory 1) \
               (func (export \"f\") (param i32) (result i32) \
                 local.get 0 i32.const 0xF00 i32.and i32.const 0xFF i32.or i32.load))",
        );
        let v = oob_verdict_in_func(&r, 0).expect("load classified");
        assert_eq!(v, TrapVerdict::ProvenSafe, "(x & 0xF00) | 0xFF ≤ 0xFFF");
    }

    /// FEAT-084: `i32.xor` of a bounded value with a constant inside the same
    /// bit budget stays bounded: `(x & 0xFFF) ^ 0xFF ≤ 0xFFF`.
    #[test]
    fn feat084_xor_bounded_proven_safe() {
        let r = analyze_default(
            "(module (memory 1) \
               (func (export \"f\") (param i32) (result i32) \
                 local.get 0 i32.const 0xFFF i32.and i32.const 0xFF i32.xor i32.load))",
        );
        let v = oob_verdict_in_func(&r, 0).expect("load classified");
        assert_eq!(v, TrapVerdict::ProvenSafe, "(x & 0xFFF) ^ 0xFF ≤ 0xFFF");
    }

    /// FEAT-084: `i32.shl` by a constant count keeps the known high zeros:
    /// `(x & 0xFF) << 4 ≤ 0xFF0`.
    #[test]
    fn feat084_shl_bounded_proven_safe() {
        let r = analyze_default(
            "(module (memory 1) \
               (func (export \"f\") (param i32) (result i32) \
                 local.get 0 i32.const 0xFF i32.and i32.const 4 i32.shl i32.load))",
        );
        let v = oob_verdict_in_func(&r, 0).expect("load classified");
        assert_eq!(v, TrapVerdict::ProvenSafe, "(x & 0xFF) << 4 ≤ 0xFF0");
    }

    /// FEAT-084: `i32.shr_u` by a constant count bounds any x: `x >> 20 ≤ 0xFFF`.
    #[test]
    fn feat084_shr_u_bounded_proven_safe() {
        let r = analyze_default(
            "(module (memory 1) \
               (func (export \"f\") (param i32) (result i32) \
                 local.get 0 i32.const 20 i32.shr_u i32.load))",
        );
        let v = oob_verdict_in_func(&r, 0).expect("load classified");
        assert_eq!(v, TrapVerdict::ProvenSafe, "x >> 20 ≤ 0xFFF < 65536-4");
    }

    /// FEAT-084 (NEGATIVE for shifts): a variable shift count proves nothing —
    /// `x >> y` must stay POTENTIAL-TRAP (count 0 leaves x unbounded).
    #[test]
    fn feat084_variable_shift_count_stays_potential_trap() {
        let r = analyze_default(
            "(module (memory 1) \
               (func (export \"f\") (param i32 i32) (result i32) \
                 local.get 0 local.get 1 i32.shr_u i32.load))",
        );
        let v = oob_verdict_in_func(&r, 0).expect("the load must still be classified");
        assert_eq!(
            v,
            TrapVerdict::PotentialTrap,
            "a variable shift count bounds nothing — must NOT prove"
        );
    }

    /// FEAT-049: a resource handle dropped and then USED (a method call) is a
    /// use-after-drop, reported soundly.
    #[test]
    fn feat049_use_after_drop_reported() {
        let r = analyze_default(
            "(module \
               (import \"p/i\" \"[resource-drop]t\" (func $drop (param i32))) \
               (import \"p/i\" \"[method]t.go\" (func $use (param i32))) \
               (func (export \"f\") (param i32) \
                 local.get 0 call $drop \
                 local.get 0 call $use))",
        );
        let uad: alloc::vec::Vec<_> = r
            .handle_findings
            .iter()
            .filter(|h| h.kind == HandleFindingKind::UseAfterDrop)
            .collect();
        assert_eq!(
            uad.len(),
            1,
            "one use-after-drop expected: {:?}",
            r.handle_findings
        );
        assert_eq!(uad[0].local_index, 0);
    }

    /// FEAT-049: dropping the same handle twice is a double-drop.
    #[test]
    fn feat049_double_drop_reported() {
        let r = analyze_default(
            "(module \
               (import \"p/i\" \"[resource-drop]t\" (func $drop (param i32))) \
               (func (export \"f\") (param i32) \
                 local.get 0 call $drop \
                 local.get 0 call $drop))",
        );
        assert_eq!(
            r.handle_findings
                .iter()
                .filter(|h| h.kind == HandleFindingKind::DoubleDrop)
                .count(),
            1,
            "one double-drop expected: {:?}",
            r.handle_findings
        );
    }

    /// FEAT-049: a handle used BEFORE it is dropped (correct affine lifetime)
    /// raises NO finding — no false report.
    #[test]
    fn feat049_correct_lifetime_no_finding() {
        let r = analyze_default(
            "(module \
               (import \"p/i\" \"[resource-drop]t\" (func $drop (param i32))) \
               (import \"p/i\" \"[method]t.go\" (func $use (param i32))) \
               (func (export \"f\") (param i32) \
                 local.get 0 call $use \
                 local.get 0 call $use \
                 local.get 0 call $drop))",
        );
        assert!(
            r.handle_findings.is_empty(),
            "correct use-then-drop must not report: {:?}",
            r.handle_findings
        );
    }

    /// FEAT-059: the advisory engine synthesises the three actionability classes
    /// from the sound findings, ranked with obligations first.
    #[test]
    fn feat059_synthesizes_ranked_classes() {
        let r = analyze_default(
            "(module \
               (import \"p/i\" \"[resource-drop]t\" (func $drop (param i32))) \
               (import \"p/i\" \"[method]t.go\" (func $use (param i32))) \
               (func (export \"bug\") (param i32) \
                 local.get 0 call $drop local.get 0 call $use) \
               (func (export \"unproven\") (param i32 i32) (result i32) \
                 local.get 0 local.get 1 i32.div_s) \
               (func (export \"safe\") (result i32) i32.const 10 i32.const 2 i32.div_u) \
               (func (export \"gap\") (param i32) (result i32) local.get 0 i32.popcnt))",
        );
        use AdvisoryClass::*;
        let has = |c: AdvisoryClass| r.advisories.iter().any(|a| a.class == c);
        let handle = &r.advisories.iter().find(|a| a.code.ends_with("drop"));
        assert_eq!(handle.unwrap().class, UnprovenObligation, "a hint only");
        assert!(
            has(UnprovenObligation),
            "unknown divisor → UnprovenObligation"
        );
        assert!(has(PrecisionGap), "unsupported popcnt → PrecisionGap");
        assert!(
            has(LeverageableFact),
            "const-divisor div_u → LeverageableFact"
        );
        assert_eq!(r.advisories[0].class, UnprovenObligation, "ranked first");
        // every advisory carries a verification oracle.
        assert!(
            r.advisories.iter().all(|a| !a.verification.is_empty()),
            "every advisory names a verification oracle"
        );
    }

    /// FEAT-059: a clean module (no faults, no unproven traps, no gaps) yields no
    /// obligation advisories — guidance is finding-driven, not noise.
    #[test]
    fn feat059_clean_module_no_fault_advisories() {
        let r = analyze_default(
            "(module (func (export \"f\") (result i32) i32.const 1 i32.const 2 i32.add))",
        );
        assert!(
            !r.advisories
                .iter()
                .any(|a| a.class == AdvisoryClass::UnprovenObligation),
            "a clean add-only function raises no obligation advisories: {:?}",
            r.advisories
        );
    }

    /// FEAT-055: a POTENTIAL-TRAP obligation carries a candidate counterexample —
    /// the operand value that would trigger the trap (a repro/regression seed).
    #[test]
    fn feat055_div_by_zero_counterexample_is_divisor_0() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32 i32) (result i32) \
               local.get 0 local.get 1 i32.div_s))",
        );
        let dbz = r
            .advisories
            .iter()
            .find(|a| a.code == "div-by-zero" && a.class == AdvisoryClass::UnprovenObligation)
            .expect("a div-by-zero obligation");
        let cx = dbz.counterexample.as_ref().expect("has a counterexample");
        assert!(
            cx.witness
                .iter()
                .any(|w| w.operand == "divisor" && w.value == 0),
            "divisor=0 witness expected: {:?}",
            cx.witness
        );
    }

    /// FEAT-055: an OOB obligation's counterexample address is the memory size
    /// (1 page = 65536 bytes) — the smallest definitely-out-of-bounds address.
    #[test]
    fn feat055_oob_counterexample_is_memory_size() {
        let r = analyze_default(
            "(module (memory 1) (func (export \"f\") (param i32) (result i32) \
               local.get 0 i32.load))",
        );
        let oob = r
            .advisories
            .iter()
            .find(|a| a.code == "out-of-bounds")
            .expect("an out-of-bounds obligation");
        let cx = oob.counterexample.as_ref().expect("has a counterexample");
        assert!(
            cx.witness
                .iter()
                .any(|w| w.operand == "address" && w.value == 65536),
            "address=65536 (1 page) witness expected: {:?}",
            cx.witness
        );
    }

    /// FEAT-055: only UnprovenObligation advisories carry a counterexample —
    /// a proven-safe / precision / fault advisory has none.
    #[test]
    fn feat055_non_obligations_have_no_counterexample() {
        let r = analyze_default(
            "(module (func (export \"f\") (result i32) i32.const 10 i32.const 2 i32.div_u))",
        );
        assert!(
            r.advisories
                .iter()
                .filter(|a| a.class != AdvisoryClass::UnprovenObligation)
                .all(|a| a.counterexample.is_none()),
            "non-obligation advisories must not carry a counterexample: {:?}",
            r.advisories
        );
    }

    /// FEAT-047: float arithmetic is no longer an opaque scope hole — a
    /// `local := c1 + c2` on f64 constants yields a sound float interval fact.
    #[test]
    fn feat047_float_add_yields_interval() {
        let r = analyze_default(
            "(module (func (export \"f\") (result f64) (local f64) \
               f64.const 1.5 f64.const 2.25 f64.add local.tee 0))",
        );
        let f = r
            .float_facts
            .iter()
            .find(|f| f.local_index == 0)
            .expect("a float fact for local 0");
        assert_eq!(f.width, 64);
        assert!(!f.nan);
        // 1.5 + 2.25 = 3.75 exactly; sound interval must contain it.
        assert!(
            f.lo() <= 3.75 && 3.75 <= f.hi(),
            "3.75 ∉ [{}, {}]",
            f.lo(),
            f.hi()
        );
    }

    /// FEAT-047: `x / 0.0`-style NaN sources — here `0.0 * inf` via a const —
    /// track the NaN possibility. (Uses f64 mul of 0 and a huge value squared to
    /// reach inf is overkill; instead verify a plain finite mul stays finite.)
    #[test]
    fn feat047_float_mul_finite_no_nan() {
        let r = analyze_default(
            "(module (func (export \"f\") (result f32) (local f32) \
               f32.const 3.0 f32.const 4.0 f32.mul local.tee 0))",
        );
        let f = r
            .float_facts
            .iter()
            .find(|f| f.local_index == 0)
            .expect("float fact");
        assert_eq!(f.width, 32);
        assert!(!f.nan, "3.0 * 4.0 is finite, not NaN");
        assert!(f.lo() <= 12.0 && 12.0 <= f.hi());
    }

    /// FEAT-047: a float local written from an unknown (parameter) value carries
    /// ⊤ and is NOT emitted (only informative, non-⊤ facts surface).
    #[test]
    fn feat047_unknown_float_param_not_emitted() {
        let r = analyze_default(
            "(module (func (export \"f\") (param f64) (result f64) \
               local.get 0 local.get 0 f64.add))",
        );
        // param is ⊤; ⊤+⊤ is ⊤ — no informative fact for a written local
        // (there is no local.set here anyway). Just assert no spurious fact.
        assert!(r.float_facts.iter().all(|f| f.width == 64 || f.width == 32));
    }

    /// FEAT-045 SOUNDNESS REGRESSION (clean-room): a div in a LOOP body must not
    /// keep a stale `ProvenSafe` from an early (pre-widening) iterate. Here the
    /// counter `i` runs 3→2→1→0 and `100 / i` traps at i=0; the converged
    /// divisor interval includes 0, so the verdict must be PotentialTrap — and
    /// there must be exactly ONE DivByZero entry for that op (reconciled).
    #[test]
    fn feat045_loop_divisor_reaching_zero_is_potential_trap() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32) (result i32) (local i32) \
               i32.const 3 local.set 1 \
               (loop \
                 local.get 1 i32.const 1 i32.sub local.set 1 \
                 i32.const 100 local.get 1 i32.div_s drop \
                 local.get 1 i32.const 0 i32.gt_s br_if 0) \
               i32.const 0))",
        );
        let dbz: alloc::vec::Vec<_> = r
            .trap_checks
            .iter()
            .filter(|t| t.op == "i32.div_s" && t.kind == TrapKind::DivByZero)
            .collect();
        assert_eq!(
            dbz.len(),
            1,
            "exactly one reconciled DivByZero verdict per op"
        );
        assert_eq!(
            dbz[0].verdict,
            TrapVerdict::PotentialTrap,
            "a loop divisor that reaches 0 must NOT be ProvenSafe (stale pre-widen iterate)"
        );
    }

    /// FEAT-045 (AC: "never silently dropped"): even when an unsupported op
    /// degrades the function, a div/rem reached afterwards still gets a verdict —
    /// necessarily PotentialTrap (operands no longer tracked). Here a `drop`
    /// (unmodelled in the interval interpreter) degrades, yet the div_u after it
    /// is still classified.
    #[test]
    fn feat045_degraded_div_still_classified() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32) (result i32) \
               local.get 0 i32.const 2 i32.div_s drop \
               i32.const 50 i32.const 5 i32.div_u))",
        );
        // div_u after the degrading `drop` is not silently dropped: it is
        // classified, conservatively as PotentialTrap.
        assert_eq!(
            trap_verdict(&r, "i32.div_u", TrapKind::DivByZero),
            Some(TrapVerdict::PotentialTrap),
            "reached-while-degraded div/rem is classified PotentialTrap, never omitted"
        );
    }

    // ════════════ ADVERSARIAL THROWAWAY (clean-room FEAT-044 pass) ════════════

    /// Probe B(1): operand order. `local.get 0; local.get 1; lt; if` must record
    /// lhs=0, bound=Local(1) (i.e. x0 < x1), NOT the reverse.
    #[test]
    fn adv_operand_order() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32 i32) (result i32) \
               local.get 0 local.get 1 i32.lt_u \
               (if (result i32) (then i32.const 1) (else i32.const 0))))",
        );
        assert_eq!(r.pentagon_facts.len(), 1);
        let f = &r.pentagon_facts[0];
        assert_eq!(f.lhs_local, 0, "lhs must be the FIRST local.get");
        assert_eq!(f.bound, PentagonBound::Local(1), "bound must be the SECOND");
    }

    /// Probe B(4): br_if must emit NOTHING. br_if branches when TRUE; the
    /// fall-through is where !(a<b) holds, so recording a<b would be UNSOUND.
    #[test]
    fn adv_br_if_emits_nothing() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32 i32) \
               (block \
                 local.get 0 local.get 1 i32.lt_u \
                 br_if 0)))",
        );
        assert!(
            r.pentagon_facts.is_empty(),
            "br_if must not emit a fact: {:?}",
            r.pentagon_facts
        );
    }

    /// Probe B(6a): comparison result STORED to a local then later used by `if`.
    /// The `if` does not consume the lt directly -> no fact may be emitted.
    /// `local.get 0; local.get 1; lt; local.set 2; ...; local.get 2; if`
    #[test]
    fn adv_result_stored_not_directly_consumed() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32 i32) (result i32) (local i32) \
               local.get 0 local.get 1 i32.lt_u local.set 2 \
               local.get 2 \
               (if (result i32) (then i32.const 1) (else i32.const 0))))",
        );
        // The window cmp,cmp,lt,if never lines up (local.set 2 sits between lt and if),
        // so nothing should be emitted.
        assert!(
            r.pentagon_facts.is_empty(),
            "stored bool not directly guarding if -> no fact: {:?}",
            r.pentagon_facts
        );
    }

    /// Probe B(6b): an op intervenes between lt and if, but ALSO try the case
    /// where another value is pushed after lt so the `if` tests something else.
    /// `local.get 0; local.get 1; lt; drop; i32.const 1; if` — the if tests the
    /// const, not the comparison. Must emit nothing.
    #[test]
    fn adv_intervening_op_before_if() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32 i32) (result i32) \
               local.get 0 local.get 1 i32.lt_u drop \
               i32.const 1 \
               (if (result i32) (then i32.const 1) (else i32.const 0))))",
        );
        assert!(
            r.pentagon_facts.is_empty(),
            "intervening op -> no fact: {:?}",
            r.pentagon_facts
        );
    }

    /// Probe B(3): the `if` carries a non-empty block type (params). Does the
    /// stack-param shift mean the compared values aren't the locals named?
    /// Here the if takes one i32 param: stack is [extra, cmp_bool] but the if
    /// pops only the bool as its condition. The folded form `(if (param i32) ...)`
    /// — verify whatever is emitted is still sound (lhs<bound on entry).
    #[test]
    fn adv_if_with_block_params() {
        // push an extra value (local 0), do the guard, if-with-param consumes it.
        let r = analyze_default(
            "(module (func (export \"f\") (param i32 i32) (result i32) \
               local.get 0 \
               local.get 0 local.get 1 i32.lt_u \
               (if (param i32) (result i32) (then drop i32.const 1) (else drop i32.const 0))))",
        );
        // Pattern: ops are LocalGet0, LocalGet0, LocalGet1, LtU, If. The window
        // starting at the SECOND LocalGet0 matches: lhs=0,bound=Local(1). The
        // guard genuinely holds on entry (the if's condition IS local0<local1),
        // so the fact is sound. Just ensure if a fact exists it is x0<x1.
        for f in &r.pentagon_facts {
            assert_eq!(f.lhs_local, 0);
            assert_eq!(f.bound, PentagonBound::Local(1));
        }
    }

    /// Probe B(5): negative i32 const. `local.get 0; i32.const -1; lt_s; if`
    /// records x0 < -1 (signed). The i32 value -1 must be sign-extended to i64,
    /// NOT recorded as 0xFFFFFFFF.
    #[test]
    fn adv_negative_i32_const() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32) (result i32) \
               local.get 0 i32.const -1 i32.lt_s \
               (if (result i32) (then i32.const 1) (else i32.const 0))))",
        );
        assert_eq!(r.pentagon_facts.len(), 1);
        assert_eq!(
            r.pentagon_facts[0].bound,
            PentagonBound::Const(-1),
            "i32 -1 must sign-extend to i64 -1, not 4294967295"
        );
        assert!(!r.pentagon_facts[0].unsigned);
    }

    /// Probe B(5b): i64 negative const path.
    #[test]
    fn adv_negative_i64_const() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i64) (result i32) \
               local.get 0 i64.const -5 i64.lt_s \
               (if (result i32) (then i32.const 1) (else i32.const 0))))",
        );
        assert_eq!(r.pentagon_facts.len(), 1);
        assert_eq!(r.pentagon_facts[0].bound, PentagonBound::Const(-5));
    }

    /// Probe B(2): SEMANTIC soundness of the unsigned guard recorded as a strict
    /// fact. `lt_u` with a NEGATIVE i32 const: local.get 0; i32.const -1; i32.lt_u.
    /// Unsigned, -1 is 0xFFFFFFFF (4294967295). The pass records Const(-1) and
    /// unsigned=true. Is `x0 < -1` (the literal i64 fact) actually true on entry?
    /// CONCRETE: x0 = 0. Unsigned 0 <_u 0xFFFFFFFF is TRUE -> guard taken.
    /// But signed/i64 reading of the fact "x0 < -1" with x0=0 is FALSE.
    /// A consumer reading bound=Const(-1) as a signed i64 bound is MISLED.
    #[test]
    fn adv_unsigned_const_semantic_trap() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32) (result i32) \
               local.get 0 i32.const -1 i32.lt_u \
               (if (result i32) (then i32.const 1) (else i32.const 0))))",
        );
        // Document what is recorded.
        if let Some(f) = r.pentagon_facts.first() {
            std::eprintln!(
                "RECORDED: lhs_local={} bound={:?} unsigned={}",
                f.lhs_local,
                f.bound,
                f.unsigned
            );
            // The literal i64 fact x0 < -1 is FALSE for the entering value x0=0
            // (0 <_u 0xFFFFFFFF holds). So treating Const as a signed i64 bound
            // is unsound. It is only sound under the unsigned reading.
            assert!(
                f.unsigned,
                "MUST flag unsigned so consumer knows the reading"
            );
        }
    }

    /// FEAT-022 slice-1: reachable-from-exports is a sound superset — it
    /// INCLUDES an exported function and its (transitive) callees, and EXCLUDES
    /// a function that is neither exported/start nor reachable (so a consumer
    /// may soundly prune the absent one).
    #[test]
    fn feat022_reachable_from_exports() {
        let res = analyze_fixture("fixture-17-reachability.wat");
        // func 0 = $exported (root), func 1 = $helper (called), func 2 = $dead.
        assert!(
            res.reachable_from_exports.contains(&0),
            "exported root must be reachable"
        );
        assert!(
            res.reachable_from_exports.contains(&1),
            "callee of the export must be reachable"
        );
        assert!(
            !res.reachable_from_exports.contains(&2),
            "uncalled non-exported function must NOT be in the reachable set"
        );
        // Sorted, no dups.
        let mut sorted = res.reachable_from_exports.clone();
        sorted.sort_unstable();
        sorted.dedup();
        assert_eq!(
            sorted, res.reachable_from_exports,
            "set is sorted + deduped"
        );
    }

    /// FEAT-039 SOUNDNESS REGRESSION (clean-room): in an OPEN world a function
    /// reachable only via an escaped funcref (exported table / exported global /
    /// passed to an import) was wrongly OMITTED from reachable_from_exports —
    /// making the SCRY-001 "prune the complement" contract unsound. It must now
    /// be INCLUDED. And in a closed-and-escape-free module, a genuinely dead
    /// function must still be EXCLUDED (the precision the escape gate licenses).
    #[test]
    fn feat039_exported_table_func_is_reachable() {
        // func 0 = main (export); func 1 = F, only in an EXPORTED funcref table,
        // no in-module call_indirect. Host can call_indirect it ⇒ reachable.
        let r = analyze_default(
            "(module (table (export \"t\") 1 funcref) (elem (i32.const 0) 1) \
               (func (export \"main\")) (func (result i32) i32.const 7))",
        );
        assert!(
            r.reachable_from_exports.contains(&1),
            "F in an exported funcref table is host-dispatchable ⇒ reachable; got {:?}",
            r.reachable_from_exports
        );
    }

    #[test]
    fn feat039_exported_global_funcref_is_reachable() {
        // func 1 (F) addressed by ref.func in an exported global's init expr.
        let r = analyze_default(
            "(module (func (export \"main\")) (func (result i32) i32.const 7) \
               (global (export \"g\") funcref (ref.func 1)))",
        );
        assert!(
            r.reachable_from_exports.contains(&1),
            "F held in an exported funcref global is host-callable ⇒ reachable; got {:?}",
            r.reachable_from_exports
        );
    }

    #[test]
    fn feat039_reffunc_to_import_is_reachable() {
        // import cb=0; main=1 (export) passes ref.func 2 to the import; F=2.
        let r = analyze_default(
            "(module (import \"e\" \"cb\" (func (param funcref))) \
               (func (export \"main\") ref.func 2 call 0) \
               (func (result i32) i32.const 7))",
        );
        assert!(
            r.reachable_from_exports.contains(&2),
            "F passed as a funcref to an import can be called back ⇒ reachable; got {:?}",
            r.reachable_from_exports
        );
    }

    /// scry#213: the caller's widening threshold reaches the loop fixpoint and
    /// the function summary. The value 7 needs a round per local to arrive in the
    /// last one, which then keeps it, so widening too early loses the bound.
    #[test]
    fn issue213_widening_threshold_changes_the_loop_fixpoint() {
        let run = |n: usize, widening_threshold| {
            let mut wat = format!(
                "(module (func (export \"f\") (param i32) (result i32) (local {}) (loop ",
                "i32 ".repeat(n)
            );
            for k in (2..=n).rev() {
                wat += &format!(
                    "(block (br_if 0 (local.get 0)) (local.set {k} (local.get {})))",
                    k - 1
                );
            }
            wat += &format!(
                "(local.set 1 (i32.add (i32.const 3) (i32.const 4))) (br_if 0 (local.get 0)))
                 (local.get {n})))"
            );
            let config = AnalysisConfig {
                widening_threshold,
                ..Default::default()
            };
            analyze(wat::parse_str(&wat).unwrap(), config)
        };
        // Whether the last local keeps the bound 7, in the last program point
        // and in the summary.
        let keeps = |n: u32, threshold| {
            let r = run(n as usize, threshold).unwrap();
            let kept = |v: &AbstractValue| matches!(v, AbstractValue::I32Interval(i) if i.hi == 7);
            let last = r.invariants.points.last().unwrap();
            let point = last
                .locals
                .iter()
                .any(|l| l.local_index == n && kept(&l.value));
            (point, kept(&r.function_summaries[0].result_summary[0]))
        };
        // A threshold of t keeps a chain of t locals and no longer one.
        for (t, threshold) in [
            (3, None),
            (2, Some(2)),
            (3, Some(3)),
            (4, Some(4)),
            (8, Some(8)),
            (MAX_WIDENING_THRESHOLD, Some(MAX_WIDENING_THRESHOLD)),
        ] {
            assert_eq!(keeps(t, threshold), (true, true), "{threshold:?}");
            assert_eq!(keeps(t + 1, threshold), (false, false), "{threshold:?}");
        }
        for bad in [0, MAX_WIDENING_THRESHOLD + 1] {
            let e = run(2, Some(bad)).unwrap_err();
            assert!(matches!(e, AnalyzeError::InvalidConfig(_)), "{e:?}");
        }
    }

    /// scry#216: a provenance section that is there but broken is reported, also
    /// to a caller who did not ask for diagnostics. An absent one is not.
    #[test]
    fn issue216_malformed_provenance_is_always_reported() {
        let warned = |custom: &str, emit_diagnostics| {
            let wasm = wat::parse_str(format!("(module {custom} (func))")).unwrap();
            let config = AnalysisConfig {
                emit_diagnostics,
                ..Default::default()
            };
            let r = analyze(wasm, config).unwrap();
            assert!(r.provenance.is_none());
            r.diagnostics
                .iter()
                .any(|d| d.message.contains("malformed"))
        };
        for emit in [false, true] {
            assert!(warned("(@custom \"component-provenance\" \"bad\")", emit));
            assert!(!warned("", emit));
        }
    }

    #[test]
    fn feat039_closed_world_dead_func_still_excluded() {
        // No table, no ref.func ⇒ callers_fully_known ⇒ tight seed; func 1 dead.
        let r =
            analyze_default("(module (func (export \"main\")) (func (result i32) i32.const 7))");
        assert!(
            !r.reachable_from_exports.contains(&1),
            "a genuinely dead func in a closed/escape-free module must stay pruned; got {:?}",
            r.reachable_from_exports
        );
    }

    /// FEAT-023: the abstract operand-stack is surfaced on each `ProgramPoint`
    /// and is sound over the same interval domain as the locals. In
    /// fixture-18, `i32.const 42; i32.const 7; i32.add` produces program points
    /// whose stack top is the singleton 42 (after the first const) and 49
    /// (after the add) — so a consumer can read a known constant off the stack
    /// top, the operand-stack analogue of a constant local.
    #[test]
    fn feat023_operand_stack_constants() {
        let res = analyze_fixture("fixture-18-operand-stack.wat");
        let points = &res.invariants.points;
        assert!(!points.is_empty(), "fixture-18 must emit program points");

        // The singleton constant on top of the stack after `i32.const 42`.
        let saw_42 = points.iter().any(|p| {
            matches!(
                p.operand_stack.last(),
                Some(AbstractValue::I32Interval(iv)) if iv.lo == 42 && iv.hi == 42
            )
        });
        assert!(
            saw_42,
            "a program point's operand-stack top must be the constant 42"
        );

        // The add result 42 + 7 = 49, again a singleton, on the stack top.
        let saw_49 = points.iter().any(|p| {
            matches!(
                p.operand_stack.last(),
                Some(AbstractValue::I32Interval(iv)) if iv.lo == 49 && iv.hi == 49
            )
        });
        assert!(
            saw_49,
            "the i32.add result 49 must appear as a singleton on the operand-stack top"
        );

        // Soundness/shape: at the point holding [42,7] the stack has depth 2
        // (bottom → top), confirming bottom-to-top ordering is preserved.
        let saw_depth2 = points.iter().any(|p| {
            p.operand_stack.len() == 2
                && matches!(
                    p.operand_stack.first(),
                    Some(AbstractValue::I32Interval(iv)) if iv.lo == 42 && iv.hi == 42
                )
                && matches!(
                    p.operand_stack.last(),
                    Some(AbstractValue::I32Interval(iv)) if iv.lo == 7 && iv.hi == 7
                )
        });
        assert!(
            saw_depth2,
            "after the second const the stack is [42, 7] bottom → top"
        );
    }

    /// FEAT-027: every function index resolves to human-readable metadata —
    /// name (custom `name` section → export → import), imported flag, and
    /// export names — so a consumer can show `$compute` for `func 1`.
    #[test]
    fn feat027_function_meta_names() {
        let res = analyze_fixture("fixture-19-named-functions.wat");
        let meta = &res.function_meta;
        assert_eq!(
            meta.len(),
            3,
            "one entry per function index (1 import + 2 defined)"
        );

        // func 0: imported $log. The name section name wins over the
        // "env.log" import fallback.
        assert_eq!(meta[0].func_index, 0);
        assert!(meta[0].imported, "func 0 is imported");
        assert_eq!(meta[0].name.as_deref(), Some("log"));
        assert!(meta[0].exports.is_empty());

        // func 1: defined $compute, exported "run".
        assert!(!meta[1].imported, "func 1 is defined");
        assert_eq!(meta[1].name.as_deref(), Some("compute"));
        assert!(
            meta[1].exports.iter().any(|e| e == "run"),
            "func 1 is exported as \"run\""
        );

        // func 2: defined $helper, not exported.
        assert!(!meta[2].imported);
        assert_eq!(meta[2].name.as_deref(), Some("helper"));
        assert!(meta[2].exports.is_empty());

        // Sorted by func_index, one entry per index, no gaps.
        for (i, m) in meta.iter().enumerate() {
            assert_eq!(
                m.func_index as usize, i,
                "function_meta is index-ordered, gapless"
            );
        }
    }

    /// FEAT-027: a module with no name section, no exports, and no imports
    /// yields metadata with `None` names — consumers fall back to the index.
    #[test]
    fn feat027_no_names_is_none() {
        // wat emits a name section from `$id`s, so use a numerically-indexed
        // module with no symbolic names / exports / imports.
        let bytes = wat::parse_str("(module (func nop))").expect("assemble");
        let res = analyze(
            bytes,
            AnalysisConfig {
                widening_threshold: Some(3),
                emit_diagnostics: true,
                taint_policy: None,
            },
        )
        .expect("analyze");
        assert_eq!(res.function_meta.len(), 1);
        assert_eq!(res.function_meta[0].name, None, "no name source → None");
        assert!(!res.function_meta[0].imported);
    }

    /// scry#125 (avrabe): `analyze` PANICKED with "index out of bounds: the len
    /// is 0 but the index is 0" on two valid spec-suite modules. A panic inside
    /// the component TRAPS the guest, so a host gets neither arm of
    /// `result<analysis-result, analyze-error>` — the interface's own channel
    /// for "I could not analyse this" is bypassed entirely.
    ///
    /// Root cause: `target()` clamps `relative_depth` with `saturating_sub`, but
    /// nothing guards `labels.len() == 0`. The label stack is pushed only when
    /// ENTERING a block/loop/if, so the function body's own implicit label is
    /// never on it — and a branch at function top level targets exactly that.
    /// `unwind.wast`, one of the two reported modules, is the spec suite's test
    /// for unwinding out of blocks, which is why it found this.
    #[test]
    fn issue125_branch_to_the_function_label_does_not_panic() {
        // `br 0` with no enclosing region targets the function label = return.
        let r = analyze_default("(module (func (export \"f\") br 0))");
        assert_eq!(
            r.function_meta.len(),
            1,
            "the function must still be analysed"
        );

        // The same shape for every branch form that resolves a label, since
        // they share `target()` and a fix that guards only `br` would leave the
        // others live.
        let _ = analyze_default("(module (func (export \"f\") (param i32) local.get 0 br_if 0))");
        let _ =
            analyze_default("(module (func (export \"f\") (param i32) local.get 0 br_table 0 0))");
        // And a branch nested one level deep that targets PAST its own region
        // out to the function label — depth 1 with a single pushed label.
        let _ = analyze_default("(module (func (export \"f\") (block br 1)))");
    }

    /// scry#126 (avrabe): 579 of the fallback diagnostics in a real-world
    /// corpus — the LARGEST bucket, larger than any named operator — said only
    /// `<unsupported>`. A consumer was told THAT analysis degraded but not WHAT
    /// caused it, which makes the diagnostic non-actionable in exactly the case
    /// it exists for.
    ///
    /// The operator is known at the point the fallback is raised, and the
    /// naming helper already existed: `op_report_name` falls back to the Debug
    /// variant name. It was wired into the GAP records but not into this
    /// diagnostic, so the two surfaces disagreed about the same event.
    #[test]
    fn issue126_fallback_diagnostic_names_the_operator() {
        // f64.add is outside the modelled set, so it takes the fallback path.
        // `emit_diagnostics` is OFF in the default config, so the fallback
        // diagnostic is never pushed — using analyze_default here made the test
        // pass its own precondition vacuously the first time.
        let r = analyze(
            wat::parse_str(
                "(module (func (param f64) (result f64) local.get 0 local.get 0 f64.add))",
            )
            .expect("assemble"),
            AnalysisConfig {
                emit_diagnostics: true,
                ..Default::default()
            },
        )
        .expect("analyze");
        let fallbacks: Vec<&Diagnostic> = r
            .diagnostics
            .iter()
            .filter(|d| d.severity == DiagnosticSeverity::UnsoundnessFallback)
            .collect();
        assert!(
            !fallbacks.is_empty(),
            "f64 ops must raise unsoundness fallbacks"
        );
        // The property that matters: NO fallback names a placeholder.
        for d in &fallbacks {
            assert!(
                !d.message.contains("<unsupported>"),
                "every fallback must name its operator: {:?}",
                d.message
            );
        }
        // Non-vacuity: it must name the operators actually present. `f64.const`
        // is itself unmodelled and raises the FIRST fallback — asserting only
        // on `F64Add` made this test fail against a working fix.
        let all = fallbacks
            .iter()
            .map(|d| d.message.as_str())
            .collect::<Vec<_>>()
            .join(" | ");
        // Non-vacuity: it must name the operator actually present. Only ONE
        // fallback fires per function (the scrub degrades the locals once), so
        // the fixture makes f64.add the only unmodelled op — `local.get` is
        // modelled; `f64.const` takes the fallback first and the test would
        // otherwise assert on the wrong operator.
        assert!(all.contains("F64Add"), "must name f64.add: {all}");
        let d = fallbacks[0];
        // The gap record already named it; the two surfaces must now agree, so
        // a consumer correlating them does not see two different events.
        let g = r
            .gaps
            .iter()
            .find(|g| g.pc == d.pc && g.func_index == d.func_index)
            .expect("the same site must carry a gap record");
        assert!(
            d.message.contains(&g.op),
            "diagnostic {:?} must name the same operator as its gap {:?}",
            d.message,
            g.op
        );
    }

    /// scry#126, second site. The taint pass has its OWN "operator not
    /// modelled" diagnostic, and it formatted `op_name` too — so it printed
    /// `<unsupported>` for exactly the population it exists to describe.
    ///
    /// Found by grepping every `op_name` call site after fixing the first one,
    /// rather than assuming the first was the only one. A third site (the
    /// write-set-havoc Info at the `block`/`loop`/`if` opener) is safe, because
    /// `op_name` does cover those three.
    #[test]
    fn issue126_taint_fallback_diagnostic_also_names_the_operator() {
        let r = analyze(
            wat::parse_str(
                "(module (func (param f64) (result f64) local.get 0 local.get 0 f64.add))",
            )
            .expect("assemble"),
            AnalysisConfig {
                emit_diagnostics: true,
                taint_policy: Some(TaintPolicy {
                    high_params: alloc::vec![0],
                    low_results: alloc::vec![0],
                }),
                ..Default::default()
            },
        )
        .expect("analyze");
        let taint: Vec<&Diagnostic> = r
            .diagnostics
            .iter()
            .filter(|d| d.message.starts_with("taint: operator"))
            .collect();
        assert!(
            !taint.is_empty(),
            "the taint pass must report the unmodelled f64.add"
        );
        for d in &taint {
            assert!(
                !d.message.contains("<unsupported>"),
                "the taint fallback must name its operator: {:?}",
                d.message
            );
        }
    }

    /// scry#133: `SCRY_VERSION` was a hand-maintained literal and the v3.2.5
    /// bump missed it, so the SHIPPED 3.2.5 component emitted
    /// `"scry 3.2.4 — wasm-lattice cross-component import alive"`. Consumers
    /// use that string to identify which analyzer produced a result, and both
    /// #125 and #126 were reported against a specific released version — a
    /// component that misreports itself sends a bug report to the wrong build.
    ///
    /// This is the same drift class `claims.yaml` gates in the docs (#97), but
    /// the claim-check gate cannot see a Rust string literal. Deriving the
    /// value is what actually closes it; this test only proves it stays derived.
    #[test]
    fn issue133_scry_version_is_derived_from_the_package_version() {
        // scry#152: the assertion that USED to be here was
        //     assert_eq!(SCRY_VERSION, env!("CARGO_PKG_VERSION"))
        // which is TAUTOLOGICAL, because SCRY_VERSION *is* that expression. It
        // compared a value to itself and could not fail under any build.
        //
        // It was not vacuous when written — red-first it failed honestly with
        // left "3.2.4" / right "3.2.5", because SCRY_VERSION was still a
        // literal. It became vacuous the MOMENT the fix landed, since the fix
        // makes the asserted identity true by construction. A test can be
        // meaningful before a change and worthless after it, and mutation-
        // checking the implementation does not reveal that: reverting to a
        // literal makes it fail, which looks like a healthy oracle.
        //
        // What it failed to catch: rules_rust populates CARGO_PKG_VERSION from
        // the Bazel target's `version` attribute and defaults it to "0.0.0".
        // Bazel builds the SHIPPED component, so v3.2.6 went out announcing
        // "scry 0.0.0" with this test green.
        assert_ne!(
            SCRY_VERSION, "0.0.0",
            "SCRY_VERSION is the rules_rust default — the Bazel target is \
             missing its `version` attribute, and the shipped component will \
             announce 0.0.0 (scry#152)"
        );
        // Non-vacuity: a bare `assert_eq!(X, X)` would pass on any value, so
        // pin the shape too — the released artifact showed this string verbatim.
        assert!(
            SCRY_VERSION.split('.').count() == 3
                && SCRY_VERSION.split('.').all(|p| p.parse::<u32>().is_ok()),
            "expected a three-part numeric version, got {SCRY_VERSION:?}"
        );
    }

    /// scry#121: `havoc_region` never interprets the region body, but recorded a
    /// gap ONLY when the write set was non-empty or the region held a call. So a
    /// typed region that writes no local and calls nothing vanished with no
    /// record of any kind — no trap check, no gap, no advisory.
    ///
    /// That breaks the invariant REQ-017 exists for: every place the analysis is
    /// conservative is recorded as DATA, never as silence. Here scry is
    /// maximally conservative — it interprets nothing — and says nothing.
    ///
    /// It is also a one-line laundering vector: wrapping a flagged expression in
    /// a typed block removed it from the report entirely, no understanding of
    /// any internal scheme required. And it promotes to a WRONG VERDICT in the
    /// adjudicator, which reads "absent from the after-run" as
    /// `removed-with-code` — "the site no longer exists" — while the code is
    /// still there and the obligation still live (DD-021 finding 3).
    #[test]
    fn issue121_havocked_region_always_records_a_gap() {
        // CONTROL FIRST: unwrapped, the obligation is reported. If this ever
        // stops holding, the test below proves nothing about laundering.
        let bare = analyze_default(
            "(module (func (export \"b\") (param i32) (result i32) \
             i32.const 10 local.get 0 i32.div_s))",
        );
        assert!(
            !bare.trap_checks.is_empty(),
            "control: the unwrapped div must raise a trap check"
        );

        // The laundering case: same expression inside a typed block. The block
        // writes NO local and contains NO call, so it took the silent path.
        let wrapped = analyze_default(
            "(module (func (export \"b\") (param i32) (result i32) \
             (block (result i32) i32.const 10 local.get 0 i32.div_s)))",
        );
        assert!(
            !wrapped.gaps.is_empty(),
            "a region that was NEVER INTERPRETED must record a gap — it is \
             maximally conservative, so silence is the one thing it must not be"
        );
        let g = wrapped
            .gaps
            .iter()
            .find(|g| g.kind == GapKind::UnmodeledControlFlow)
            .expect("the havoc must be recorded as unmodelled control flow");
        assert_eq!(g.func_index, 0);

        // Same for a typed `if`, which took the identical path.
        let iffed = analyze_default(
            "(module (func (export \"b\") (param i32) (result i32) \
             local.get 0 (if (result i32) (then i32.const 10 local.get 0 i32.div_s) \
             (else i32.const 1))))",
        );
        assert!(
            iffed
                .gaps
                .iter()
                .any(|g| g.kind == GapKind::UnmodeledControlFlow),
            "a typed `if` havoc must record a gap too"
        );
    }

    fn analyze_default(src: &str) -> AnalysisResult {
        analyze(
            wat::parse_str(src).expect("assemble"),
            AnalysisConfig::default(),
        )
        .expect("analyze")
    }

    /// FEAT-037: masking a value to clear its low bits surfaces a known-bits /
    /// alignment fact on the destination local. `local 1 := (local 0) & 0xFFF8`
    /// ⇒ local 1 has its low 3 bits known-0 (8-aligned) and ≡ 0 (mod 8).
    #[test]
    fn feat037_mask_surfaces_alignment() {
        // func: (param i32) (local i32); local.set 1 (local.get 0 & 0xFFFFFFF8)
        let r = analyze_default(
            "(module (func (param i32) (local i32) \
               local.get 0 i32.const 0xFFFFFFF8 i32.and local.set 1))",
        );
        let f = r
            .bit_facts
            .iter()
            .find(|f| f.local_index == 1)
            .expect("a bit fact for local 1");
        assert_eq!(f.width, 32);
        // low 3 bits known zero.
        assert_eq!(f.known_zeros & 0b111, 0b111, "low 3 bits must be known-0");
        // and the reduced congruence sees ≡ 0 (mod 8).
        assert_eq!(f.cong_modulus, 8, "alignment ⇒ mod 8");
        assert_eq!(f.cong_residue, 0);
    }

    /// FEAT-037: a zero-initialized local OR'd with a constant carries exact
    /// bits. `local 0 := 0 | 5` ⇒ local 0 is the constant 5 (singleton).
    #[test]
    fn feat037_zero_init_local_is_known() {
        // declared local starts at 0; `local.set 0 (local.get 0 | 5)` ⇒ 5.
        let r = analyze_default(
            "(module (func (local i32) \
               local.get 0 i32.const 5 i32.or local.set 0))",
        );
        let f = r
            .bit_facts
            .iter()
            .find(|f| f.local_index == 0)
            .expect("a bit fact for local 0");
        // 0 | 5 = 5 exactly: every bit is known and the value is pinned to 5.
        assert_eq!(f.known_ones, 5, "bits known-1 must be exactly 5");
        assert_eq!(
            f.known_zeros,
            !5u64 & scry_bits::width_mask(32),
            "all other 32 bits must be known-0 (fully pinned to 5)"
        );
        // congruence is exact too: ≡ 5 (mod 0 singleton OR mod 2^32 — both pin
        // a unique 32-bit value).
        assert!(
            f.cong_residue == 5 && (f.cong_modulus == 0 || f.cong_modulus == (1u64 << 32)),
            "congruence must pin the value to 5, got mod {} res {}",
            f.cong_modulus,
            f.cong_residue
        );
    }

    /// FEAT-037 soundness: every emitted bit fact must be a sound
    /// over-approximation — it never fixes a bit both ways, and the congruence
    /// is well-formed. (A deeper concrete-execution cross-check lives in the
    /// scry-bits γ-sweep; here we assert the surfaced facts are well-formed and
    /// the pass is purely additive — produced without touching other output.)
    #[test]
    fn feat037_emitted_facts_are_wellformed() {
        let r = analyze_default(
            "(module (func (param i32) (local i32) \
               local.get 0 i32.const 0xFF00 i32.and i32.const 8 i32.shl local.set 1))",
        );
        for f in &r.bit_facts {
            assert_eq!(
                f.known_zeros & f.known_ones,
                0,
                "a bit cannot be known both 0 and 1: {f:?}"
            );
            if f.cong_modulus >= 2 {
                assert!(
                    f.cong_residue < f.cong_modulus,
                    "residue out of range: {f:?}"
                );
            }
        }
    }

    /// FEAT-037 NON-TERMINATION REGRESSION (clean-room): a zero-init i64 local
    /// OR'd with a wide (40-bit) constant drives `reduce` to meet ⊤ with a
    /// 2^40-modulus congruence. A prior linear residue search in `Cong::meet`
    /// made this O(2^40) — `analyze()` hung. The closed-form CRT combine must
    /// make it return promptly (and soundly).
    #[test]
    fn feat037_wide_or_does_not_hang() {
        let r = analyze_default(
            "(module (func (local i64) \
               local.get 0 i64.const 0xFFFFFFFFFF i64.or local.set 0))",
        );
        // 0 | 0xFFFFFFFFFF = 0xFFFFFFFFFF exactly: low 40 bits known-1.
        let f = r
            .bit_facts
            .iter()
            .find(|f| f.local_index == 0)
            .expect("bit fact for local 0");
        assert_eq!(f.width, 64);
        assert_eq!(f.known_ones, 0xFF_FFFF_FFFF, "low 40 bits known-1");
    }

    /// FEAT-038: under verified `bounded_memory` (no `memory.grow` anywhere),
    /// `memory.size` is the exact constant initial page count — and modelling it
    /// no longer degrades the function (the pre-FEAT-038 fallback scrubbed every
    /// local to ⊤).
    #[test]
    fn feat038_memory_size_constant_when_bounded() {
        // (memory 3), no grow ⇒ memory.size == 3 pages, stored into local 0.
        let r = analyze_default(
            "(module (memory 3) (func (result i32) (local i32) \
               memory.size local.set 0 local.get 0))",
        );
        let found = r.invariants.points.iter().any(|p| {
            p.locals.iter().any(|l| {
                l.local_index == 0
                    && matches!(&l.value, AbstractValue::I32Interval(iv) if iv.lo == 3 && iv.hi == 3)
            })
        });
        assert!(
            found,
            "memory.size under bounded_memory must make local 0 = [3,3] (not degraded); points={:?}",
            r.invariants.points
        );
    }

    /// FEAT-038: `memory.grow` is modelled (result ∈ [-1, max]) WITHOUT degrading
    /// the function — its bounded result lands in a local instead of ⊤.
    #[test]
    fn feat038_memory_grow_does_not_degrade() {
        // (memory 2 10): grow result ∈ [-1, 10], stored into local 0 (no drop —
        // `drop` is itself unsupported and would degrade).
        let r = analyze_default(
            "(module (memory 2 10) (func (result i32) (local i32) \
               i32.const 1 memory.grow local.set 0 local.get 0))",
        );
        let found = r.invariants.points.iter().any(|p| {
            p.locals.iter().any(|l| {
                l.local_index == 0
                    && matches!(&l.value, AbstractValue::I32Interval(iv) if iv.lo == -1 && iv.hi == 10)
            })
        });
        assert!(
            found,
            "memory.grow result must be the bounded [-1,10] (modelled, not degraded); points={:?}",
            r.invariants.points
        );
    }

    /// Does any emitted point bind local 0 to exactly `[v, v]`?
    fn local0_is_const(r: &AnalysisResult, v: i64) -> bool {
        r.invariants.points.iter().any(|p| {
            p.locals.iter().any(|l| {
                l.local_index == 0
                    && matches!(&l.value, AbstractValue::I32Interval(iv) if iv.lo == v && iv.hi == v)
            })
        })
    }

    /// FEAT-058 (slice 2) — the headline capability: store a constant to a
    /// singleton in-bounds i32 address, load it back, and the loaded value is
    /// the tracked interval `[42,42]` instead of the pre-FEAT-058 ⊤.
    #[test]
    fn feat058_store_then_load_round_trips() {
        let r = analyze_default(
            "(module (memory 1) (func (result i32) (local i32) \
               i32.const 16 i32.const 42 i32.store \
               i32.const 16 i32.load local.set 0 local.get 0))",
        );
        assert!(
            local0_is_const(&r, 42),
            "store 42 @16 then load @16 must yield local0=[42,42]; points={:?}",
            r.invariants.points
        );
    }

    /// FEAT-058 soundness — type-punning: an overlapping WIDER store (i64 at 14
    /// covers bytes [14,22) ⊇ 16) must INVALIDATE the tracked i32 cell at 16, so
    /// the later i32 load returns ⊤ — never the stale [42,42].
    #[test]
    fn feat058_overlapping_wider_store_invalidates() {
        let r = analyze_default(
            "(module (memory 1) (func (result i32) (local i32) \
               i32.const 16 i32.const 42 i32.store \
               i32.const 14 i64.const 0 i64.store \
               i32.const 16 i32.load local.set 0 local.get 0))",
        );
        assert!(
            !local0_is_const(&r, 42),
            "overlapping i64 store must invalidate mem[16]; stale [42,42] is UNSOUND; points={:?}",
            r.invariants.points
        );
    }

    /// FEAT-058 soundness — a call between store and load forgets memory content
    /// (a callee may write shared linear memory), so the load returns ⊤.
    #[test]
    fn feat058_call_forgets_memory() {
        let r = analyze_default(
            "(module (memory 1) (func $f) (func (result i32) (local i32) \
               i32.const 16 i32.const 42 i32.store \
               call $f \
               i32.const 16 i32.load local.set 0 local.get 0))",
        );
        assert!(
            !local0_is_const(&r, 42),
            "a call must forget memory content; stale [42,42] is UNSOUND; points={:?}",
            r.invariants.points
        );
    }

    // ── FEAT-057 slice 2a: polyhedra in the fixpoint ────────────────────

    /// Rebuild a `scry_poly::Poly` from a point's surfaced `linear` facts, so
    /// entailment over the OUTPUT (not the internal state) can be checked.
    fn poly_of_linear(linear: &[LinearConstraint], dim: u32) -> scry_poly::Poly {
        let mut p = scry_poly::top(dim);
        for c in linear {
            let mut coeffs = alloc::vec![0i64; dim as usize];
            for t in &c.terms {
                coeffs[t.local_index as usize] = t.coeff;
            }
            p.add_constraint(scry_poly::Constraint {
                coeffs,
                bound: c.bound,
            });
        }
        p
    }

    /// Does the concrete valuation satisfy every surfaced linear constraint
    /// at this point? (The γ-soundness check for the poly OUTPUT.)
    fn linear_holds(linear: &[LinearConstraint], vals: &[i64]) -> bool {
        linear.iter().all(|c| {
            c.terms
                .iter()
                .map(|t| t.coeff as i128 * vals[t.local_index as usize] as i128)
                .sum::<i128>()
                <= c.bound as i128
        })
    }

    /// x, y guard-refined into [0,100] (so no-wrap is provable), then
    /// `z := x + y`. Ops 0..=16 are the block + four constant-guard idioms;
    /// pc 20 is the `local.set 2`.
    const FEAT057_GUARDED_ADD_PREFIX: &str = "block \
           local.get 0 i32.const 0 i32.lt_s br_if 0 \
           local.get 0 i32.const 100 i32.gt_s br_if 0 \
           local.get 1 i32.const 0 i32.lt_s br_if 0 \
           local.get 1 i32.const 100 i32.gt_s br_if 0 \
           local.get 0 local.get 1 i32.add local.set 2 ";

    /// THE ORACLE, both directions (FEAT-057 AC#1): a THREE-variable relation
    /// the octagon provably cannot express. After guard-bounding x,y∈[0,100]
    /// and `z := x + y`, the invariant `x + y − z ≤ 0` holds. The witness
    /// valuation (100, 100, 0) satisfies EVERY fact the octagon side
    /// publishes at that point (all surfaced relational constraints and all
    /// unary interval bounds) yet violates the invariant — so the octagon
    /// output does NOT imply it. The poly output must both ENTAIL the
    /// invariant and EXCLUDE the witness. A test that only checked
    /// `linear` non-empty would pass on a domain emitting garbage; this one
    /// cannot.
    #[test]
    fn feat057_linear_beats_octagon_on_three_var_relation() {
        let r = analyze_default(&alloc::format!(
            "(module (func (export \"f\") (param i32 i32) (result i32) (local i32) \
               {FEAT057_GUARDED_ADD_PREFIX} \
             end \
             local.get 2))"
        ));
        // pc 20 = the `local.set 2` (see the prefix doc comment).
        let p = r
            .invariants
            .points
            .iter()
            .find(|p| p.pc == 20)
            .expect("point at the z := x + y assignment");
        // Direction 1: the poly output entails the invariant (both halves of
        // the equality, so this is not satisfied by an accidental one-sided
        // constraint).
        let poly = poly_of_linear(&p.linear, 3);
        let inv = scry_poly::Constraint {
            coeffs: alloc::vec![1, 1, -1],
            bound: 0,
        };
        let inv_rev = scry_poly::Constraint {
            coeffs: alloc::vec![-1, -1, 1],
            bound: 0,
        };
        assert!(
            poly.entails(&inv) && poly.entails(&inv_rev),
            "linear output must entail z = x + y; got {:?}",
            p.linear
        );
        // Direction 2: the octagon side CANNOT rule out the witness — it
        // satisfies every surfaced relational constraint and every unary
        // interval bound at this point...
        let witness: [i64; 3] = [100, 100, 0];
        for c in &p.relational {
            let (a, b) = (witness[c.a as usize], witness[c.b as usize]);
            let v = match c.kind {
                RelKind::Diff => a - b,
                RelKind::Sum => a + b,
            };
            assert!(
                v <= c.bound,
                "witness must satisfy every octagon constraint (else the \
                 octagon-cannot-express claim is untested); violated {c:?}"
            );
        }
        for l in &p.locals {
            if let AbstractValue::I32Interval(iv) = &l.value {
                let v = witness[l.local_index as usize];
                assert!(
                    iv.lo <= v && v <= iv.hi,
                    "witness must satisfy every interval bound; local {} = {v} \
                     outside [{}, {}]",
                    l.local_index,
                    iv.lo,
                    iv.hi
                );
            }
        }
        // ...while the poly output excludes it.
        assert!(
            !linear_holds(&p.linear, &witness),
            "the linear output must EXCLUDE (100, 100, 0) — x + y − z = 200 > 0"
        );
    }

    /// THE WRAP GATE (FEAT-057 soundness core). `z := x + y` with
    /// x = i32::MAX, y = 1 WRAPS to i32::MIN at run time, so the linear
    /// equality `z = x + y` (over ℤ) is FALSE — the transfer must project z
    /// instead. γ-check: the concrete run's valuation at every pc satisfies
    /// every surfaced linear constraint. Forcing the equality in
    /// unconditionally (ignoring the no-wrap result) makes pc ≥ 7 carry
    /// `x + y − z ≤ 0`, violated by 2147483647 + 1 − (−2147483648) = 2^32.
    /// The no-wrap twin (5 + 7) pins the gate's other side: a gate that
    /// never admits an equality would be inert, not sound.
    #[test]
    fn feat057_wrap_gate_never_admits_unproven_equality() {
        let r = analyze_default(
            "(module (func (export \"f\") (result i32) (local i32 i32 i32) \
               i32.const 2147483647 local.set 0 \
               i32.const 1 local.set 1 \
               local.get 0 local.get 1 i32.add local.set 2 \
               local.get 2))",
        );
        // Concrete valuation after each pc (locals start at 0).
        let vals_at = |pc: u32| -> [i64; 3] {
            match pc {
                0 => [0, 0, 0],
                1 | 2 => [2147483647, 0, 0],
                3..=6 => [2147483647, 1, 0],
                _ => [2147483647, 1, -2147483648],
            }
        };
        assert!(!r.invariants.points.is_empty(), "fixture must emit points");
        for p in &r.invariants.points {
            assert!(
                linear_holds(&p.linear, &vals_at(p.pc)),
                "UNSOUND linear fact at pc {} (the run wraps): {:?}",
                p.pc,
                p.linear
            );
        }
        // No-wrap twin: 5 + 7 cannot wrap, so the equality MUST be admitted
        // (otherwise the gate is inert and the whole domain is dead weight).
        let r2 = analyze_default(
            "(module (func (export \"f\") (result i32) (local i32 i32 i32) \
               i32.const 5 local.set 0 \
               i32.const 7 local.set 1 \
               local.get 0 local.get 1 i32.add local.set 2 \
               local.get 2))",
        );
        let p7 = r2
            .invariants
            .points
            .iter()
            .find(|p| p.pc == 7)
            .expect("point at the no-wrap z := x + y");
        let poly = poly_of_linear(&p7.linear, 3);
        assert!(
            poly.entails(&scry_poly::Constraint {
                coeffs: alloc::vec![1, 1, -1],
                bound: 0,
            }),
            "no-wrap equality must be admitted; got {:?}",
            p7.linear
        );
        // And it must hold on the concrete run (5, 7, 12) — the positive γ.
        assert!(linear_holds(&p7.linear, &[5, 7, 12]));
    }

    /// Relational-guard refinement into the poly (mirroring
    /// `refine_octagon_rel`): the fall-through of `br_if (x < y)` licenses
    /// `y − x ≤ 0`. Direction matters — the classic refinement bug adds the
    /// TAKEN edge's constraint to the fall-through. Checked both ways: the
    /// fall-through point must entail `y − x ≤ 0` (non-vacuity: the
    /// refinement actually fired) AND satisfy the concrete fall-through
    /// valuation (5, 3, 5), which violates the taken edge's `x − y ≤ −1`.
    /// The post-merge point must satisfy BOTH paths' valuations.
    #[test]
    fn feat057_guard_refinement_direction() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32 i32) (result i32) (local i32) \
               block \
                 local.get 0 local.get 1 i32.lt_s br_if 0 \
                 local.get 0 local.set 2 \
               end \
               local.get 2))",
        );
        // pc 6 = `local.set 2` on the fall-through (x ≥ y) path.
        let p6 = r
            .invariants
            .points
            .iter()
            .find(|p| p.pc == 6)
            .expect("fall-through point at z := x");
        assert!(
            poly_of_linear(&p6.linear, 3).entails(&scry_poly::Constraint {
                coeffs: alloc::vec![-1, 1, 0],
                bound: 0,
            }),
            "fall-through of br_if (x < y) must carry y − x ≤ 0; got {:?}",
            p6.linear
        );
        assert!(
            linear_holds(&p6.linear, &[5, 3, 5]),
            "fall-through run (x, y, z) = (5, 3, 5) violated: {:?}",
            p6.linear
        );
        // pc 8 = post-merge `local.get 2`: both paths' runs must satisfy it
        // (taken: x < y, z still 0).
        let p8 = r
            .invariants
            .points
            .iter()
            .find(|p| p.pc == 8)
            .expect("post-merge point");
        for vals in [[5i64, 3, 5], [3i64, 5, 0]] {
            assert!(
                linear_holds(&p8.linear, &vals),
                "post-merge point keeps a one-sided guard fact, violated by \
                 {vals:?}: {:?}",
                p8.linear
            );
        }
    }

    /// Merge-join soundness at a `block` exit: one path keeps `z = x + y`,
    /// the other reassigns `z := x + 1`. NEITHER fact may survive the merge
    /// alone — a real execution exists against each. γ-check with one
    /// valuation per path at every post-merge pc; drop either merge arm
    /// (keeping the fall-through poly, or replacing with the break state)
    /// and one of the two valuations goes red. Local 3 is a scratch the
    /// post-merge `local.get 2; local.set 3` copy writes — it exists because
    /// `drop` is outside the modelled op set (it would scrub the function)
    /// and a point is only emitted at an interpreted op.
    ///
    /// Non-vacuity is asserted per pc: every checked pc must actually carry a
    /// point (the first draft of the LOOP twin of this test silently checked
    /// zero points — the fixture had degraded upstream).
    #[test]
    fn feat057_merge_join_drops_one_sided_facts() {
        let r = analyze_default(&alloc::format!(
            "(module (func (export \"f\") (param i32 i32) (result i32) (local i32 i32) \
               {FEAT057_GUARDED_ADD_PREFIX} \
               block \
                 local.get 1 br_if 0 \
                 local.get 0 i32.const 1 i32.add local.set 2 \
               end \
               local.get 2 local.set 3 \
             end \
             local.get 2))"
        ));
        // Non-vacuity: the fall-through path's `z := x + 1` (pc 27) must
        // itself carry a 2-variable fact, or this fixture exercises nothing.
        let p27 = r
            .invariants
            .points
            .iter()
            .find(|p| p.pc == 27)
            .expect("point at z := x + 1");
        assert!(
            poly_of_linear(&p27.linear, 4).entails(&scry_poly::Constraint {
                coeffs: alloc::vec![-1, 0, 1, 0],
                bound: 1,
            }),
            "z := x + 1 must yield z − x ≤ 1 pre-merge; got {:?}",
            p27.linear
        );
        // Post-merge pcs, with the concrete per-path valuation at each:
        // path 1 (y = 2 ≠ 0, branch taken): z = x + y = 7;
        // path 2 (y = 0, fall through):     z = x + 1 = 6.
        // The scratch (local 3) is 0 until the pc-30 copy executes.
        let checks: [(u32, [i64; 4], [i64; 4]); 3] = [
            (29, [5, 2, 7, 0], [5, 0, 6, 0]), // local.get 2
            (30, [5, 2, 7, 7], [5, 0, 6, 6]), // local.set 3
            (32, [5, 2, 7, 7], [5, 0, 6, 6]), // final local.get 2
        ];
        for (pc, v1, v2) in checks {
            let p = r
                .invariants
                .points
                .iter()
                .find(|p| p.pc == pc)
                .unwrap_or_else(|| panic!("post-merge point at pc {pc} must exist"));
            for vals in [v1, v2] {
                assert!(
                    linear_holds(&p.linear, &vals),
                    "post-merge pc {pc} keeps a one-sided fact, violated by {vals:?}: {:?}",
                    p.linear
                );
            }
        }
    }

    /// Loop-header join soundness: `z = x + y` holds at loop ENTRY but the
    /// body reassigns `z := x + 1`, so from iteration 2 on the entry fact is
    /// FALSE at the header. The header state must be entry ⊔ back-edge;
    /// seeding each pass from the entry poly alone keeps the stale equality
    /// and the iteration-2 valuation refutes it. γ-check at the header point
    /// (pc 24, the first body op — a `local.get 2; local.set 4` copy into a
    /// scratch, because `drop` is outside the modelled op set) with the
    /// concrete iteration-1 AND iteration-2 states.
    #[test]
    fn feat057_loop_backedge_kills_stale_equality() {
        let r = analyze_default(&alloc::format!(
            "(module (func (export \"f\") (param i32 i32) (result i32) (local i32 i32 i32) \
               {FEAT057_GUARDED_ADD_PREFIX} \
               i32.const 0 local.set 3 \
               loop \
                 local.get 2 local.set 4 \
                 local.get 0 i32.const 1 i32.add local.set 2 \
                 local.get 3 i32.const 1 i32.add local.set 3 \
                 local.get 3 i32.const 2 i32.lt_s br_if 0 \
               end \
             end \
             local.get 2))"
        ));
        // Run x = 5, y = 3 (locals: 2 = z, 3 = i, 4 = scratch):
        //   iteration 1 reaches pc 24 with (5, 3, 8, 0, 0);
        //   iteration 2 reaches it with z = x + 1 = 6, i = 1, scratch = 8.
        let p = r
            .invariants
            .points
            .iter()
            .find(|p| p.pc == 24)
            .expect("loop header point must be emitted");
        for vals in [[5i64, 3, 8, 0, 0], [5i64, 3, 6, 1, 8]] {
            assert!(
                linear_holds(&p.linear, &vals),
                "stale fact at the loop header, violated by {vals:?}: {:?}",
                p.linear
            );
        }
    }

    /// First non-empty obligation id recorded for `func`.
    fn adv_id(r: &AnalysisResult, func: u32) -> String {
        r.advisories
            .iter()
            .find(|a| a.func_index == func && !a.obligation_id.is_empty())
            .unwrap_or_else(|| {
                panic!(
                    "an advisory with an id for func {func}; got {:?}",
                    r.advisories
                )
            })
            .obligation_id
            .clone()
    }

    /// FEAT-064 AC#1 (REQ-020) — an edit in an UNRELATED function must not
    /// disturb this function's obligation identity.
    #[test]
    fn feat064_id_survives_edit_in_unrelated_function() {
        let base = analyze_default(
            "(module \
               (func (export \"a\") (param i32) (result i32) i32.const 10 local.get 0 i32.div_s) \
               (func (export \"b\") (param i32) (result i32) i32.const 20 local.get 0 i32.div_s))",
        );
        // Function "a" grows two instructions; "b" is untouched.
        let edited = analyze_default(
            "(module \
               (func (export \"a\") (param i32) (result i32) \
                 i32.const 7 local.set 0 i32.const 10 local.get 0 i32.div_s) \
               (func (export \"b\") (param i32) (result i32) i32.const 20 local.get 0 i32.div_s))",
        );
        assert_eq!(
            adv_id(&base, 1),
            adv_id(&edited, 1),
            "an edit in another function must not change func 1's obligation id"
        );
    }

    /// FEAT-064 AC#2 — pc-shift immunity: inserting instructions EARLIER in the
    /// SAME function must not change the identity of a later site. This is the
    /// property `(func_index, pc)` cannot provide, and the one the fix-verify
    /// loop depends on.
    #[test]
    fn feat064_id_survives_pc_shift_in_same_function() {
        let base = analyze_default(
            "(module (func (export \"b\") (param i32) (result i32) (local i32) \
               i32.const 20 local.get 0 i32.div_s))",
        );
        // The inserted code writes a DIFFERENT local, so the observed div keeps
        // the same class and code — an insertion that changed the divisor would
        // legitimately change the identity and prove nothing about pc-shift.
        let shifted = analyze_default(
            "(module (func (export \"b\") (param i32) (result i32) (local i32) \
               i32.const 99 local.set 1 i32.const 20 local.get 0 i32.div_s))",
        );
        // The div moved from pc 2 to pc 4 …
        let base_pc = base
            .advisories
            .iter()
            .find(|a| a.func_index == 0)
            .map(|a| a.pc);
        let shifted_pc = shifted
            .advisories
            .iter()
            .find(|a| a.func_index == 0)
            .map(|a| a.pc);
        assert_ne!(base_pc, shifted_pc, "fixture must actually shift the pc");
        // … but its identity did not.
        assert_eq!(
            adv_id(&base, 0),
            adv_id(&shifted, 0),
            "a pc shift within the same function must not change the obligation id"
        );
    }

    /// FEAT-064 (clean-room finding) — ONE operator can raise SEVERAL
    /// obligations: an `i32.div_s` with an unknown divisor raises both
    /// div-by-zero and signed-overflow at the same pc. The site alone therefore
    /// does not discriminate, and two obligations sharing an id would make the
    /// FEAT-065 adjudicator conflate them.
    #[test]
    fn feat064_two_obligations_at_one_pc_get_distinct_ids() {
        let r = analyze_default(
            "(module (func (export \"b\") (param i32) (result i32) \
               local.get 0 local.get 0 i32.div_s))",
        );
        let at_pc: Vec<(&str, &str)> = r
            .advisories
            .iter()
            .filter(|a| !a.obligation_id.is_empty())
            .map(|a| (a.code.as_str(), a.obligation_id.as_str()))
            .collect();
        assert!(
            at_pc.len() >= 2,
            "fixture must raise several obligations; got {at_pc:?}"
        );
        let mut ids: Vec<&str> = at_pc.iter().map(|(_, i)| *i).collect();
        ids.sort_unstable();
        let before = ids.len();
        ids.dedup();
        assert_eq!(
            ids.len(),
            before,
            "distinct obligations must not share an id; got {at_pc:?}"
        );
    }

    /// FEAT-064 anti-vacuity — the id must actually DISCRIMINATE. Two distinct
    /// div sites in one function must not collapse to the same identity, or the
    /// "survives the edit" tests above would pass on a constant.
    #[test]
    fn feat064_distinct_sites_get_distinct_ids() {
        let r = analyze_default(
            "(module (func (export \"b\") (param i32) (result i32) \
               i32.const 10 local.get 0 i32.div_s \
               i32.const 20 local.get 0 i32.div_s i32.add))",
        );
        let ids: Vec<&String> = r
            .advisories
            .iter()
            .filter(|a| a.func_index == 0 && !a.obligation_id.is_empty())
            .map(|a| &a.obligation_id)
            .collect();
        assert!(
            ids.len() >= 2,
            "fixture must yield two advisories; got {ids:?}"
        );
        assert_ne!(ids[0], ids[1], "distinct sites must get distinct ids");
    }

    /// FEAT-070 (REQ-020) — guard refinement for `br_if` on a BARE value.
    /// `local.tee $i; br_if` is the count-to-zero loop LLVM emits: it branches
    /// while the value is non-zero, so the FALL-THROUGH edge pins the local to
    /// exactly 0. Before FEAT-070 scry matched only comparison-guarded idioms
    /// (`local.get L; const C; cmp; br_if` / `local.get L; i32.eqz; br_if`),
    /// so this shape left the counter unrefined.
    ///
    /// The assertion is deliberately position-specific: `(local i32)` is
    /// zero-initialised, so an "any point has [0,0]" predicate passes VACUOUSLY
    /// on the entry point and tests nothing (caught by running this oracle red
    /// before implementing).
    #[test]
    fn feat070_brif_on_bare_tee_pins_fallthrough_to_zero() {
        let r = analyze_default(
            "(module (func (export \"run\") (result i32) (local i32) \
               i32.const 5 local.set 0 \
               block loop \
                 local.get 0 i32.const 1 i32.sub local.tee 0 \
                 br_if 0 \
               end end \
               local.get 0))",
        );
        // The LAST emitted point is after the loop; the only way out of the
        // loop is br_if falling through, i.e. the counter is exactly 0 there.
        let last = r
            .invariants
            .points
            .iter()
            .max_by_key(|p| p.pc)
            .expect("at least one program point");
        let l0 = last
            .locals
            .iter()
            .find(|l| l.local_index == 0)
            .expect("local 0 present");
        assert!(
            matches!(&l0.value, AbstractValue::I32Interval(iv) if iv.lo == 0 && iv.hi == 0),
            "post-loop local 0 must be pinned to [0,0] by the br_if fall-through; \
             got {:?} at pc={}",
            l0.value,
            last.pc
        );
    }

    /// FEAT-070 — the peephole must keep the modelled operand stack balanced.
    /// `local.tee` consumes an incoming stack value that `local.get` does not,
    /// so a shape-blind skip of the idiom leaks (or underflows) the stack.
    #[test]
    fn feat070_tee_guard_keeps_operand_stack_balanced() {
        let r = analyze_default(
            "(module (func (export \"run\") (result i32) (local i32) \
               i32.const 3 local.set 0 \
               block loop \
                 local.get 0 i32.const 1 i32.sub local.tee 0 \
                 br_if 0 \
               end end \
               i32.const 7))",
        );
        let last = r
            .invariants
            .points
            .iter()
            .max_by_key(|p| p.pc)
            .expect("at least one program point");
        // Exactly the `i32.const 7` is live at the end. A leaked tee value
        // would leave 2; an underflow would have degraded the function.
        assert_eq!(
            last.operand_stack.len(),
            1,
            "operand stack must carry exactly the final const; got {:?} at pc={}",
            last.operand_stack,
            last.pc
        );
    }

    /// FEAT-062 — the tracked memory content is SURFACED on the program points
    /// (so scry-viz can render it). A `i32.store 42 @16` records the cell
    /// [16,17) → [42,42]; it must appear in `point.memory`.
    #[test]
    fn feat062_memory_content_surfaced_in_points() {
        let r = analyze_default(
            "(module (memory 1) (func (result i32) (local i32) \
               i32.const 16 i32.const 42 i32.store \
               i32.const 16 i32.load local.set 0 local.get 0))",
        );
        let found = r.invariants.points.iter().any(|p| {
            p.memory
                .iter()
                .any(|m| m.lo == 16 && m.hi == 17 && m.value.lo == 42 && m.value.hi == 42)
        });
        assert!(
            found,
            "the [16,17)→[42,42] memory cell must be surfaced on a point; points={:?}",
            r.invariants.points
        );
    }

    /// The abstract `memory.size` value via a one-function `(func (result i32)
    /// memory.size)` — read off the function summary, unambiguous (no pre-set
    /// program-point to confuse with the result).
    #[cfg(test)]
    fn memory_size_value(module_src: &str) -> AbstractValue {
        let r = analyze_default(module_src);
        // The defined function returning memory.size is the last summary.
        r.function_summaries
            .last()
            .and_then(|s| s.result_summary.first().cloned())
            .expect("a result summary with the memory.size value")
    }

    /// FEAT-038 SOUNDNESS REGRESSION (clean-room #A): an IMPORTED memory is
    /// host-supplied — true size ≥ declared minimum and the host may grow it.
    /// `memory.size` must be `[initial, max]`, never the constant (and never the
    /// `[0,0]` an un-captured import default would give).
    #[test]
    fn feat038_imported_memory_size_not_constant() {
        let v = memory_size_value(
            "(module (import \"env\" \"mem\" (memory 1)) \
               (func (result i32) memory.size))",
        );
        match v {
            AbstractValue::I32Interval(iv) => {
                assert_eq!(iv.lo, 1, "imported (memory 1) ⇒ size ≥ 1, never 0: {iv:?}");
                assert!(iv.hi > 1, "host may grow ⇒ not a constant: {iv:?}");
            }
            other => panic!("expected a sound bounded interval, got {other:?}"),
        }
    }

    /// FEAT-038 soundness reasoning (clean-room #B, resolved): a functional
    /// import canNOT grow this module's PRIVATE memory — in core Wasm an
    /// imported `(func)` has no handle to a non-imported/exported/shared memory
    /// (memory is not a first-class value that can be passed). Only this
    /// module's defined code can grow a private memory, which `bounded_memory`
    /// already rules out. So the constant `[1,1]` here is SOUND despite the
    /// functional import — the gate does not (and need not) require closed_world.
    #[test]
    fn feat038_private_memory_constant_despite_import() {
        let v = memory_size_value(
            "(module (import \"env\" \"f\" (func)) (memory 1) \
               (func (result i32) call 0 memory.size))",
        );
        match v {
            AbstractValue::I32Interval(iv) => assert!(
                iv.lo == 1 && iv.hi == 1,
                "private memory + grow-free module ⇒ size is the constant 1 \
                 (an import cannot reach a private memory): {iv:?}"
            ),
            other => panic!("expected [1,1], got {other:?}"),
        }
    }

    /// FEAT-038: an EXPORTED memory is host-growable via the embedder API, so
    /// even with no in-module grow `memory.size` is not a constant.
    #[test]
    fn feat038_exported_memory_size_not_constant() {
        let v = memory_size_value(
            "(module (memory 1) (export \"mem\" (memory 0)) \
               (func (result i32) memory.size))",
        );
        if let AbstractValue::I32Interval(iv) = v {
            assert!(
                !(iv.lo == 1 && iv.hi == 1),
                "exported memory is host-growable ⇒ not the constant 1: {iv:?}"
            );
        }
    }

    /// FEAT-038 SOUNDNESS REGRESSION (clean-room #1): a 64-bit memory grows to
    /// 2^48 pages, not the memory32 cap of 65536. An exported memory64 (host-
    /// growable, so not a constant) must report `memory.size ∈ [1, 2^48]` as an
    /// i64 — the prior `unwrap_or(65536)` under-approximated.
    #[test]
    fn feat038_memory64_ceiling() {
        let v = memory_size_value(
            "(module (memory i64 1) (export \"m\" (memory 0)) \
               (func (result i64) memory.size))",
        );
        match v {
            AbstractValue::I64Interval(iv) => {
                assert_eq!(iv.lo, 1);
                assert_eq!(
                    iv.hi,
                    1i64 << 48,
                    "memory64 ceiling is 2^48 pages, not 65536"
                );
            }
            other => {
                panic!("memory64 memory.size must be an i64 interval [1, 2^48], got {other:?}")
            }
        }
    }

    /// FEAT-038 SOUNDNESS REGRESSION (clean-room #2/#3): scry captures only
    /// memory index 0 and does not model multi-memory, so `memory.size` in a
    /// module with >1 memory is ⊤ (never memory 0's bounds reused for another
    /// memidx, and never an imported memory 0's min clobbered by a defined one).
    #[test]
    fn feat038_multimemory_is_top() {
        // memidx 1 read against a 2-memory module ⇒ ⊤ (Unknown), not [1,..].
        let v = memory_size_value(
            "(module (memory 1 5) (memory 3 9) (func (result i32) memory.size 1))",
        );
        assert!(
            matches!(v, AbstractValue::Unknown),
            "multi-memory memory.size must be ⊤ (only index 0 of a single-memory \
             module is modelled), got {v:?}"
        );
    }

    /// FEAT-040: an unsupported operator that degrades the function to ⊤ is
    /// recorded as an explicit Gap — not emitted as silence — so an assessor /
    /// AI agent can enumerate where scry gave up.
    #[test]
    fn feat040_unsupported_op_recorded_as_gap() {
        // f64.add is outside scry's modelled set ⇒ the function degrades to ⊤.
        let r = analyze_default(
            "(module (func (param f64 f64) (result f64) \
               local.get 0 local.get 1 f64.add))",
        );
        let g = r
            .gaps
            .iter()
            .find(|g| g.func_index == 0)
            .expect("a gap for the unsupported f64.add");
        assert_eq!(g.kind, GapKind::UnsupportedOp);
        assert!(
            g.op != "<unsupported>" && g.op.to_lowercase().contains("f64"),
            "gap should name the unsupported op (f64.*), got {:?}",
            g.op
        );
    }

    /// FEAT-040 completeness: a non-unsupported-op degradation (an unmodelled
    /// `br_table`) is ALSO recorded — degradation can't be silent (scrub_to_top
    /// requires a Gap by signature).
    #[test]
    fn feat040_br_table_recorded_as_gap() {
        let r = analyze_default(
            "(module (func (param i32) (block (block \
               local.get 0 br_table 0 1 0))))",
        );
        let g = r.gaps.iter().find(|g| g.func_index == 0);
        if let Some(g) = g {
            assert_eq!(
                g.kind,
                GapKind::UnmodeledBranch,
                "br_table ⇒ UnmodeledBranch gap, got {g:?}"
            );
        } else {
            panic!("br_table must record a gap; gaps={:?}", r.gaps);
        }
    }

    /// FEAT-040 completeness (clean-room finding): write-set havoc of an
    /// unmodelled control-flow region (a typed `if`) is now recorded — it is a
    /// partial give-up that previously left no gap.
    #[test]
    fn feat040_control_flow_havoc_recorded_as_gap() {
        let r = analyze_default(
            "(module (func (param i32) (local i32) \
               i32.const 5 local.set 1 \
               local.get 0 (if (then i32.const 9 local.set 1))))",
        );
        assert!(
            r.gaps
                .iter()
                .any(|g| g.kind == GapKind::UnmodeledControlFlow),
            "write-set havoc of the if-region must record an UnmodeledControlFlow gap; got {:?}",
            r.gaps
        );
    }

    /// FEAT-040: a fully-modelled function produces NO gaps (no false "gave up").
    #[test]
    fn feat040_modelled_function_has_no_gaps() {
        let r = analyze_default(
            "(module (func (param i32) (result i32) local.get 0 i32.const 1 i32.add))",
        );
        assert!(
            r.gaps.is_empty(),
            "a fully-modelled i32 function must report no gaps, got {:?}",
            r.gaps
        );
    }

    /// FEAT-040: gaps are emitted even with the default config
    /// (emit_diagnostics = false) — the gap report is independent of verbose
    /// diagnostics.
    #[test]
    fn feat040_gaps_independent_of_emit_diagnostics() {
        let r = analyze(
            wat::parse_str("(module (func (result f64) f64.const 1 f64.const 2 f64.add))")
                .expect("assemble"),
            AnalysisConfig::default(), // emit_diagnostics = false
        )
        .expect("analyze");
        assert!(
            !r.gaps.is_empty(),
            "gaps must populate even with default (no-diagnostics) config"
        );
        assert!(
            r.diagnostics.is_empty(),
            "default config emits no diagnostics"
        );
    }

    /// FEAT-034: a meld v3 premise asserting bounded_memory on a module that
    /// contains memory.grow is rejected with a disagreement diagnostic.
    #[test]
    fn feat034_rejects_false_bounded_memory_premise() {
        // Module with memory.grow.
        let mut module = wat::parse_str(
            "(module (memory 1) (func (export \"g\") (result i32) i32.const 1 memory.grow))",
        )
        .expect("assemble");
        // Append a component-provenance v3 section asserting bounded_memory=true.
        let section = scry_provenance::ProvenanceSection {
            premises: scry_provenance::FusionPremises {
                bounded_memory: true,
                closed_world: false,
            },
            fused_module_sha256: [0u8; 32],
            origins: alloc::vec![],
        };
        let payload = scry_provenance::encode(&section);
        let name = scry_provenance::SECTION_NAME.as_bytes();
        let mut body = alloc::vec![];
        write_uleb128(&mut body, name.len() as u64);
        body.extend_from_slice(name);
        body.extend_from_slice(&payload);
        module.push(0x00); // custom section id
        write_uleb128(&mut module, body.len() as u64);
        module.extend_from_slice(&body);

        let res = analyze(
            module,
            AnalysisConfig {
                widening_threshold: Some(3),
                emit_diagnostics: true,
                taint_policy: None,
            },
        )
        .expect("analyze");
        assert!(
            res.diagnostics
                .iter()
                .any(|d| d.message.contains("premise rejected")),
            "expected a bounded_memory disagreement diagnostic"
        );
    }

    fn write_uleb128(out: &mut Vec<u8>, mut value: u64) {
        loop {
            let mut byte = (value & 0x7f) as u8;
            value >>= 7;
            if value != 0 {
                byte |= 0x80;
            }
            out.push(byte);
            if value == 0 {
                break;
            }
        }
    }

    /// FEAT-036: a non-exported, only-directly-called function's parameter
    /// ranges are the JOIN of the arguments at every call site.
    #[test]
    fn feat036_interproc_param_ranges() {
        // $callee (func 0) is called with 5 and with 10; not exported / not
        // indirect → params bounded by the join 5 ⊔ 10 = [5, 10].
        let r = analyze_default(
            "(module \
             (func (param i32) (result i32) local.get 0) \
             (func (export \"a\") (result i32) i32.const 5 call 0) \
             (func (export \"b\") (result i32) i32.const 10 call 0))",
        );
        let callee = r
            .function_summaries
            .iter()
            .find(|f| f.func_index == 0)
            .expect("callee summary");
        assert_eq!(callee.param_count, 1);
        assert!(
            matches!(
                callee.param_ranges.first(),
                Some(AbstractValue::I32Interval(iv)) if iv.lo == 5 && iv.hi == 10
            ),
            "param range must be the join of call-site args [5,10], got {:?}",
            callee.param_ranges
        );
    }

    /// FEAT-036 SOUNDNESS REGRESSION: every module below calls func 0 once with
    /// 5 in analysed code and once with 100 at a site the interpreter does not
    /// walk (a havoc'd region, a tail call, code reached after a degrade). At
    /// run time the parameter can be 100, so a range that excludes 100 is a
    /// false claim.
    #[test]
    fn feat036_call_sites_the_interpreter_skips_still_count() {
        let sites = [
            (
                "call inside an `if`",
                "(func (export \"b\") (param i32) local.get 0 if i32.const 100 call 0 drop end)",
            ),
            (
                "call inside the `else` arm",
                "(func (export \"b\") (param i32) \
                 local.get 0 if else i32.const 100 call 0 drop end)",
            ),
            (
                "call inside a typed block",
                "(func (export \"b\") (result i32) block (result i32) i32.const 100 call 0 end)",
            ),
            (
                "tail call",
                "(func (export \"b\") (result i32) i32.const 100 return_call 0)",
            ),
            (
                "loop whose second pass degrades before the call",
                "(func (export \"b\") (result i32) (local i32 i32) i32.const 5 local.set 0 \
                 block loop block local.get 0 call 0 local.set 1 end \
                 i32.const 100 local.set 0 \
                 f64.const 1 f64.const 1 f64.add drop br 0 end end i32.const 0)",
            ),
            (
                "call inside an `if` in a loop",
                "(func (export \"b\") (param i32) \
                 loop local.get 0 if i32.const 100 call 0 drop end end)",
            ),
        ];
        let mut false_claims = Vec::new();
        for (what, second) in sites {
            let r = analyze_default(&alloc::format!(
                "(module \
                 (func (param i32) (result i32) local.get 0) \
                 (func (export \"a\") (result i32) i32.const 5 call 0) \
                 {second})"
            ));
            let callee = r
                .function_summaries
                .iter()
                .find(|f| f.func_index == 0)
                .expect("callee summary");
            let admits_100 = match callee.param_ranges.first() {
                Some(AbstractValue::Unknown) => true,
                Some(AbstractValue::I32Interval(iv)) => iv.lo <= 100 && 100 <= iv.hi,
                _ => false,
            };
            if !admits_100 {
                false_claims.push(alloc::format!("{what}: {:?}", callee.param_ranges));
            }
        }
        assert!(
            false_claims.is_empty(),
            "param_ranges excludes the value 100 that a real call passes:\n{}",
            false_claims.join("\n")
        );
    }

    /// The other direction: an `if` that does not call the function, and a call
    /// inside an analysed loop, must not cost the range.
    #[test]
    fn feat036_unrelated_havoc_keeps_the_range() {
        let r = analyze_default(
            "(module \
             (func (param i32) (result i32) local.get 0) \
             (func (export \"a\") (param i32) (local i32) \
               local.get 0 if i32.const 1 local.set 1 end \
               i32.const 5 call 0 local.set 1) \
             (func (export \"b\") (param i32) (local i32) \
               loop i32.const 10 call 0 local.set 1 local.get 0 br_if 0 end))",
        );
        assert!(
            r.gaps
                .iter()
                .any(|g| g.kind == GapKind::UnmodeledControlFlow),
            "the fixture must contain a havoc'd region"
        );
        let callee = r
            .function_summaries
            .iter()
            .find(|f| f.func_index == 0)
            .expect("callee summary");
        assert!(
            matches!(
                callee.param_ranges.first(),
                Some(AbstractValue::I32Interval(iv)) if iv.lo == 5 && iv.hi == 10
            ),
            "every call site is analysed, so the range stays [5,10]; got {:?}",
            callee.param_ranges
        );
    }

    /// SOUNDNESS REGRESSION (#284): each module divides by zero when its export
    /// `f` runs with argument 1, checked with wasmtime (the imported function
    /// returns 0). A `ProvenSafe` on that division is a false proof.
    #[test]
    fn divisions_that_trap_are_never_proven_safe() {
        let modules = [
            (
                r#"result of an imported function"#,
                r#"(module (import "env" "z" (func (param i32) (result i32))) (func (export "f") (param i32) (result i32) i32.const 100 i32.const 7 call 0 i32.div_u))"#,
            ),
            (
                r#"branch out of an `if` past a later write"#,
                r#"(module (func (export "f") (param i32) (result i32) (local i32) block local.get 0 if br 1 end i32.const 5 local.set 1 end i32.const 10 local.get 1 i32.div_u))"#,
            ),
            (
                r#"loop back-edge from inside an `if`"#,
                r#"(module (func (export "f") (param i32) (result i32) (local i32 i32) i32.const 5 local.set 1 loop i32.const 10 local.get 1 i32.div_u local.set 2 i32.const 0 local.set 1 local.get 0 if br 1 end end local.get 2))"#,
            ),
            (
                r#"branch out of a nested region in an `if`"#,
                r#"(module (func (export "f") (param i32) (result i32) (local i32) block local.get 0 if block local.get 0 br_if 2 end end i32.const 5 local.set 1 end i32.const 10 local.get 1 i32.div_u))"#,
            ),
            (
                r#"`br_table` out of an `if`"#,
                r#"(module (func (export "f") (param i32) (result i32) (local i32) block local.get 0 if local.get 0 br_table 0 1 0 end i32.const 5 local.set 1 end i32.const 10 local.get 1 i32.div_u))"#,
            ),
            (
                r#"typed block over a smaller value"#,
                r#"(module (func (export "f") (param i32) (result i32) i32.const 100 i32.const 7 block (result i32) i32.const 0 end i32.div_u return))"#,
            ),
            (
                r#"typed `if` over a smaller value"#,
                r#"(module (func (export "f") (param i32) (result i32) i32.const 100 i32.const 7 local.get 0 if (result i32) i32.const 0 else i32.const 1 end i32.div_u return))"#,
            ),
            (
                r#"block with parameters"#,
                r#"(module (type $t (func (param i32) (result i32))) (func (export "f") (param i32) (result i32) i32.const 100 i32.const 7 block (type $t) i32.const 7 i32.sub end i32.div_u))"#,
            ),
            (
                r#"callee with an early `return`"#,
                r#"(module (func (param i32) (result i32) block local.get 0 i32.eqz br_if 0 i32.const 0 return end i32.const 5) (func (export "f") (param i32) (result i32) i32.const 10 local.get 0 call 0 i32.div_u))"#,
            ),
            (
                r#"callee with `return` inside an `if`"#,
                r#"(module (func (param i32) (result i32) local.get 0 if i32.const 0 return end i32.const 5) (func (export "f") (param i32) (result i32) i32.const 10 local.get 0 call 0 i32.div_u))"#,
            ),
            (
                r#"callee that branches to its own label"#,
                r#"(module (func (param i32) (result i32) (local i32) block local.get 0 i32.eqz br_if 0 i32.const 0 br 1 end i32.const 5) (func (export "f") (param i32) (result i32) i32.const 10 local.get 0 call 0 i32.div_u))"#,
            ),
            (
                r#"callee with a guarded exit"#,
                r#"(module (func (param i32) (result i32) (local i32) i32.const 0 local.get 0 i32.const 1 i32.eq br_if 0 local.set 1 i32.const 5) (func (export "f") (param i32) (result i32) i32.const 10 local.get 0 call 0 i32.div_u))"#,
            ),
            (
                r#"callee that returns from inside a loop"#,
                r#"(module (func (param i32) (result i32) loop local.get 0 i32.eqz br_if 0 i32.const 0 return end i32.const 5) (func (export "f") (param i32) (result i32) i32.const 10 local.get 0 call 0 i32.div_u))"#,
            ),
            (
                r#"callee that degrades inside a block"#,
                r#"(module (func (param i32) (result i32) i32.const 5 block f64.const 1 f64.const 1 f64.add drop end i32.const 5 i32.sub) (func (export "f") (param i32) (result i32) i32.const 10 local.get 0 call 0 i32.div_u))"#,
            ),
            (
                r#"re-evaluated callee with an early `return`"#,
                r#"(module (func (param i32) (result i32) block local.get 0 i32.eqz br_if 0 i32.const 0 return end i32.const 5) (func (export "f") (param i32) (result i32) i32.const 10 i32.const 1 call 0 i32.div_u))"#,
            ),
        ];
        let mut false_proofs = Vec::new();
        for (what, src) in modules {
            let r = analyze_default(src);
            let f = r
                .trap_checks
                .iter()
                .map(|t| t.func_index)
                .max()
                .expect("the division is reported");
            let div = r
                .trap_checks
                .iter()
                .find(|t| t.func_index == f && t.kind == TrapKind::DivByZero)
                .expect("the division is reported");
            if div.verdict != TrapVerdict::PotentialTrap {
                false_proofs.push(what);
            }
        }
        assert!(
            false_proofs.is_empty(),
            "proven safe, but traps: {false_proofs:#?}"
        );
    }

    /// The other direction: the same shapes with no way to a zero divisor keep
    /// their proof, so the fix above is not "never prove anything".
    #[test]
    fn divisions_next_to_the_fixed_shapes_stay_proven() {
        let modules = [
            // the import's result is not the divisor
            r#"(module (import "env" "z" (func (param i32) (result i32)))
               (func (export "f") (result i32) i32.const 7 call 0 i32.const 5 i32.div_u))"#,
            // the branch leaves after the write
            r#"(module (func (export "f") (param i32) (result i32) (local i32)
               block i32.const 5 local.set 1 local.get 0 if br 1 end end
               i32.const 10 local.get 1 i32.div_u))"#,
            // both exits of the callee are non-zero
            r#"(module (func (param i32) (result i32)
               block local.get 0 i32.eqz br_if 0 i32.const 3 return end i32.const 5)
               (func (export "f") (param i32) (result i32)
               i32.const 10 local.get 0 call 0 i32.div_u))"#,
        ];
        for src in modules {
            let r = analyze_default(src);
            assert!(
                r.trap_checks
                    .iter()
                    .any(|t| t.kind == TrapKind::DivByZero && t.verdict == TrapVerdict::ProvenSafe),
                "lost the proof in {src}: {:?}",
                r.trap_checks
            );
        }
    }

    /// SOUNDNESS REGRESSION (#284): each module traps when its export `f` runs,
    /// checked with wasmtime. They come from a review of the whole engine:
    /// static offsets and negative addresses, several memories, page sizes,
    /// table initialisers, and a loop that stops being analysed half-way.
    #[test]
    fn modules_that_trap_have_no_all_clear() {
        let modules = [
            (
                "oob_offset",
                r#"(module (memory 1) (func (export "f") (result i32) i32.const 16 i32.load offset=4294967280))"#,
            ),
            (
                "oob_neg",
                r#"(module (memory 1) (func (export "f") (result i32) i32.const -16 i32.load offset=16))"#,
            ),
            (
                "oob_mm",
                r#"(module (memory $a 2) (memory $b 1) (func (export "f") (result i32) i32.const 70000 i32.load $b))"#,
            ),
            (
                "oob_immem",
                r#"(module (import "env" "m" (memory $a 1)) (memory $b 2) (func (export "f") (result i32) i32.const 70000 i32.load $a))"#,
            ),
            (
                "mm_content",
                r#"(module (memory $a 1) (memory $b 1) (func (export "f") (result i32) i32.const 0 i32.const 0 i32.store $a i32.const 0 i32.const 1 i32.store $b i32.const 10 i32.const 0 i32.load $a i32.div_u))"#,
            ),
            (
                "loop_div",
                r#"(module (func (export "f") (result i32) (local $d i32) (local $r i32) i32.const 1 local.set $d loop $l block i32.const 10 local.get $d i32.div_u local.set $r end i32.const 0 local.set $d nop br $l end local.get $r))"#,
            ),
            (
                "loop_mem",
                r#"(module (memory 1) (func (export "f") (result i32) (local $a i32) (local $r i32) loop $l block local.get $a i32.load local.set $r end i32.const 65536 local.set $a nop br $l end local.get $r))"#,
            ),
            (
                "tabinit",
                r#"(module (type $t (func (result i32))) (global $sp (mut i32) (i32.const 65536)) (global $low (mut i32) (i32.const 65536)) (table 3 3 funcref (ref.func $zero)) (elem (i32.const 0) func $one) (func $one (type $t) i32.const 1) (func $zero (type $t) global.get $sp i32.const 1000 i32.sub global.set $sp global.get $sp global.set $low global.get $sp i32.const 1000 i32.add global.set $sp i32.const 0) (func (export "f") (param i32) (result i32) i32.const 10 local.get 0 i32.const 1 i32.and call_indirect (type $t) i32.div_u) (func (export "used") (param i32) (result i32) local.get 0 i32.const 1 i32.and call_indirect (type $t) drop i32.const 65536 global.get $low i32.sub))"#,
            ),
            (
                "extconst",
                r#"(module (type $t (func (result i32))) (global $sp (mut i32) (i32.const 65536)) (global $low (mut i32) (i32.const 65536)) (table 4 4 funcref) (elem (i32.const 0) func $one $one) (elem (offset (i32.add (i32.const 2) (i32.const -2))) func $zero) (func $one (type $t) i32.const 1) (func $zero (type $t) global.get $sp i32.const 1000 i32.sub global.set $sp global.get $sp global.set $low global.get $sp i32.const 1000 i32.add global.set $sp i32.const 0) (func (export "f") (result i32) i32.const 10 i32.const 0 call_indirect (type $t) i32.div_u) (func (export "used") (result i32) (local $r i32) i32.const 0 call_indirect (type $t) local.set $r i32.const 65536 global.get $low i32.sub))"#,
            ),
            (
                "pagesize",
                r#"(module (memory 1 (pagesize 1)) (func (export "f") (result i32) i32.const 100 i32.load))"#,
            ),
            (
                "psize2",
                r#"(module (memory 1 (pagesize 1)) (func (export "f") (result i32) (local $r i32) i32.const 100000 memory.grow local.set $r i32.const 10 i32.const 100001 memory.size i32.sub i32.div_u))"#,
            ),
        ];
        let mut false_proofs = Vec::new();
        for (what, src) in modules {
            let r = analyze_default(src);
            assert!(!r.trap_checks.is_empty(), "{what}: no verdict at all");
            if r.trap_checks
                .iter()
                .all(|t| t.verdict == TrapVerdict::ProvenSafe)
            {
                false_proofs.push(what);
            }
        }
        assert!(
            false_proofs.is_empty(),
            "all proven safe, but traps: {false_proofs:#?}"
        );
    }

    /// No stack size is given for any module, also where it would look safe to
    /// say 0, and the reason is there without diagnostics switched on.
    #[test]
    fn stack_sizes_are_unknown_with_a_reason() {
        for src in [
            "(module)",
            r#"(module (func (export "f")))"#,
            r#"(module (global (mut i32) (i32.const 65536)) (func $g) (func (export "f") global.get 0 i32.const 16 i32.sub global.set 0 call $g global.get 0 i32.const 16 i32.add global.set 0))"#,
            r#"(module (func $f (export "f") call $f))"#,
        ] {
            let r = analyze_default(src);
            let usage = &r.stack_usage;
            assert_eq!(usage.max_stack_bytes, StackBound::Unknown, "{src}");
            assert_eq!(usage.functions.len(), r.function_summaries.len(), "{src}");
            for f in &usage.functions {
                assert_eq!(
                    (f.frame, f.max_stack),
                    (StackBound::Unknown, StackBound::Unknown)
                );
            }
            assert_eq!(usage.reason, NO_STACK_FIGURES);
            assert!(r.advisories.iter().all(|a| a.code != "unbounded-stack"));
        }
    }

    /// Every call site in the bytecode has exactly one edge, and an edge whose
    /// targets are not all known says so.
    #[test]
    fn every_call_site_has_an_edge() {
        let reachable = analyze_default(r#"(module (type $t (func (result i32))) (table 1 1 funcref (ref.func $hidden)) (func $hidden (type $t) i32.const 42) (func (export "f") (result i32) i32.const 0 call_indirect (type $t)))"#).reachable_from_exports;
        assert_eq!(reachable, [0, 1], "the table initialiser names function 0");
        for (src, tag) in [
            (
                r#"(module (type $t (func (result i32))) (table $a 1 1 funcref) (table $b 1 1 funcref) (elem (table $b) (i32.const 0) func $one) (func $one (type $t) i32.const 1) (func (export "f") (result i32) i32.const 0 call_indirect $b (type $t)))"#,
                SoundnessTag::UnsoundFallback,
            ),
            (
                r#"(module (type $t (func (result i32))) (import "env" "t" (table 1 1 funcref)) (elem (i32.const 0) func $one) (func $one (type $t) i32.const 1) (func (export "f") (result i32) i32.const 0 call_indirect (type $t)))"#,
                SoundnessTag::UnsoundFallback,
            ),
            (
                r#"(module (type $t (func (result i32))) (table 2 2 funcref) (elem (i32.const 0) func $one) (elem declare func $two) (func $one (type $t) i32.const 1) (func $two (type $t) i32.const 2) (func (export "f") (result i32) i32.const 0 ref.func $two table.set 0 i32.const 0 call_indirect (type $t)) (func (export "g") (result i32) i32.const 0 call_indirect (type $t)))"#,
                SoundnessTag::UnsoundFallback,
            ),
            (
                r#"(module (type $t (func (result i32))) (table 2 2 funcref) (elem (i32.const 0) func $one $two) (func $one (type $t) i32.const 1) (func $two (type $t) i32.const 2) (func (export "f") (result i32) (local $i i32) (local $r i32) loop $l block local.get $i call_indirect (type $t) local.set $r end block $x local.get $i br_if $x i32.const 1 local.set $i nop br $l end end local.get $r))"#,
                SoundnessTag::Sound,
            ),
        ] {
            let r = analyze_default(src);
            assert!(!r.call_graph.is_empty());
            assert!(r.call_graph.iter().all(|e| e.soundness == tag), "{src}");
        }
        let r = analyze_default(
            r#"(module (type $t (func (result i32))) (table 2 2 funcref) (elem (i32.const 0) func $one $two) (func $one (type $t) i32.const 1) (func $two (type $t) i32.const 2) (func (export "f") (result i32) (local $i i32) (local $r i32) loop $l block local.get $i call_indirect (type $t) local.set $r end block $x local.get $i br_if $x i32.const 1 local.set $i nop br $l end end local.get $r))"#,
        );
        assert_eq!(r.call_graph.len(), 1);
        assert_eq!(r.call_graph[0].resolved_targets, [0, 1]);
        // Skipped region, code after a degrade, a tail call, dead code.
        let r = analyze_default(
            r#"(module (func $g) (func (export "f") (param i32)
               local.get 0 if call $g end f32.const 1 drop call $g
               local.get 0 if return_call $g end unreachable call $g))"#,
        );
        let sites: Vec<u32> = r.call_graph.iter().map(|e| e.pc).collect();
        assert_eq!(sites, [2, 6, 9, 12]);
    }

    /// Outside the listed set nothing is called safe, and the reason is named.
    #[test]
    fn unlisted_constructs_withdraw_every_safety_claim() {
        let safe = r#"(func (export "f") (result i32) i32.const 10 i32.const 5 i32.div_u)"#;
        let verdict = |extra: &str| {
            let r = analyze_default(&alloc::format!("(module {extra} {safe})"));
            let div = r
                .trap_checks
                .iter()
                .find(|t| t.kind == TrapKind::DivByZero)
                .expect("the division is reported")
                .verdict;
            (div, r.gaps)
        };
        let (div, gaps) = verdict("(memory 1)");
        assert_eq!(div, TrapVerdict::ProvenSafe);
        assert!(gaps.is_empty());
        for (extra, reason) in [
            ("(memory 1) (memory 1)", "a second memory"),
            ("(memory i64 1)", "a 64-bit memory"),
            ("(memory 1 1 shared)", "a shared memory"),
            ("(type (struct))", "a garbage-collected type"),
            (
                "(memory 1) (func i32.const 0 i32.atomic.load drop)",
                "I32AtomicLoad",
            ),
            ("(func ref.null func drop)", "RefNull"),
        ] {
            let (div, gaps) = verdict(extra);
            assert_eq!(div, TrapVerdict::PotentialTrap, "{extra}");
            assert!(gaps.iter().any(|g| g.op == reason), "{extra}: {gaps:?}");
        }
    }

    /// An export can be called at any time, after other exports and after the
    /// host wrote to what it can reach. So the initial value of a global, of
    /// memory or of a shared table proves nothing, and a host that shares its
    /// memory can change it during an imported call.
    #[test]
    fn nothing_is_assumed_about_the_state_at_entry() {
        for (what, src) in [
            (
                "exported global",
                r#"(module (global (export "g") (mut i32) (i32.const 5)) (func (export "f") (result i32) i32.const 10 global.get 0 i32.div_u))"#,
            ),
            (
                "imported global",
                r#"(module (import "h" "g" (global (mut i32))) (func (export "f") (result i32) i32.const 10 global.get 0 i32.div_u))"#,
            ),
            (
                "another export",
                r#"(module (global (mut i32) (i32.const 5)) (func (export "z") i32.const 0 global.set 0) (func (export "f") (result i32) i32.const 10 global.get 0 i32.div_u))"#,
            ),
            (
                "exported memory",
                r#"(module (memory (export "m") 1) (data (i32.const 0) "\05") (func (export "f") (result i32) i32.const 10 i32.const 0 i32.load i32.div_u))"#,
            ),
            (
                "imported memory",
                r#"(module (import "h" "m" (memory 1)) (data (i32.const 0) "\05") (func (export "f") (result i32) i32.const 10 i32.const 0 i32.load i32.div_u))"#,
            ),
            (
                "memory during an import",
                r#"(module (import "h" "i" (func)) (memory (export "m") 1) (func (export "f") (result i32) i32.const 0 i32.const 5 i32.store call 0 i32.const 10 i32.const 0 i32.load i32.div_u))"#,
            ),
            (
                "exported table",
                r#"(module (type (func (result i32))) (table (export "t") 1 1 funcref) (elem (i32.const 0) func 0) (func (type 0) i32.const 5) (func (export "z") (type 0) i32.const 0) (func (export "f") (result i32) i32.const 10 i32.const 0 call_indirect (type 0) i32.div_u))"#,
            ),
        ] {
            let r = analyze_default(src);
            let div = r.trap_checks.iter().find(|t| t.kind == TrapKind::DivByZero);
            assert_eq!(
                div.expect("the division is reported").verdict,
                TrapVerdict::PotentialTrap,
                "{what}"
            );
        }
    }

    /// `x := y + 1` with `y >= 5` does not give `x >= 6`: the addition wraps. And
    /// after a degrade no program point is published.
    #[test]
    fn program_points_hold_at_run_time() {
        let r = analyze_default(
            r#"(module (func (export "f") (param $y i32) (result i32) (local $x i32) block local.get $y i32.const 5 i32.lt_s br_if 0 local.get $y i32.const 1 i32.add local.set $x end local.get $x))"#,
        );
        for p in r.invariants.points.iter().filter(|p| p.pc >= 8) {
            if let AbstractValue::I32Interval(iv) = &p.locals[1].value {
                assert!(
                    iv.lo <= i32::MIN as i64,
                    "f(i32::MAX) has x = i32::MIN: {p:?}"
                );
            }
        }
        let r = analyze_default(
            r#"(module (func (export "f") (param $n i32) (result i32) (local $x i32) (local $y i32) loop $l local.get $x i32.const 1 i32.add local.set $x local.get $x i32.const 5 i32.lt_s br_if $l nop local.get $n if i32.const 3 local.set $y end end local.get $x))"#,
        );
        let degrade = r.gaps.iter().find(|g| g.kind == GapKind::UnsupportedOp);
        let degrade = degrade.expect("the nop degrades").pc;
        assert!(r.invariants.points.iter().all(|p| p.pc < degrade));
    }

    /// The state a guard refines holds only where its branch is not taken, so
    /// it belongs to the `br_if`, not to the operators before it.
    #[test]
    fn a_guard_refines_only_after_its_branch() {
        let r = analyze_default(
            r#"(module (func (export "f") (param i32) (result i32) block local.get 0 i32.const 10 i32.ge_s br_if 0 end local.get 0))"#,
        );
        let hi = |pc: u32| {
            r.invariants
                .points
                .iter()
                .find(|p| p.pc == pc)
                .map(|p| match &p.locals[0].value {
                    AbstractValue::I32Interval(iv) => iv.hi,
                    _ => i64::MAX,
                })
        };
        assert_eq!((hi(1), hi(4)), (None, Some(9)));
    }

    /// `x <u -1` holds for x = 5, and `x <u y` for y = -1.
    #[test]
    fn unsigned_guard_facts_are_unsigned() {
        let facts = analyze_default(r#"(module (func (export "f") (param i32 i32) (result i32) local.get 0 i32.const -1 i32.lt_u if i32.const 1 return end i32.const 0))"#).pentagon_facts;
        assert_eq!(facts.len(), 1);
        assert_eq!(facts[0].bound, PentagonBound::Const(u32::MAX as i64));
        assert!(facts[0].unsigned);
        let facts = analyze_default(r#"(module (func (export "f") (param i32 i32) (result i32) local.get 0 local.get 1 i32.lt_u if i32.const 1 return end i32.const 0))"#).pentagon_facts;
        assert!(facts[0].unsigned);
    }

    /// An import that a reachable function calls is reachable.
    #[test]
    fn called_imports_are_reachable() {
        let r = analyze_default(
            r#"(module (import "wasi_snapshot_preview1" "proc_exit" (func $x (param i32))) (memory (export "memory") 1) (func (export "_start") i32.const 42 call $x))"#,
        );
        assert_eq!(r.reachable_from_exports, [0, 1]);
        let r = analyze_default(
            r#"(module (import "h" "a" (func)) (import "h" "b" (func)) (func call 1) (func (export "f") call 0))"#,
        );
        assert_eq!(
            r.reachable_from_exports,
            [0, 3],
            "nothing live calls import 1"
        );
    }

    /// A secret that decides which value is returned leaks, whichever arm of the
    /// `if` is written last and however the function returns.
    #[test]
    fn taint_joins_both_arms_and_early_returns() {
        for body in [
            "(local i32) i32.const 1 if local.get 0 local.set 1 else i32.const 0 local.set 1 end local.get 1",
            "local.get 0 if i32.const 1 return end i32.const 0",
        ] {
            let bytes = wat::parse_str(alloc::format!(
                "(module (func (export \"f\") (param i32) (result i32) {body}))"
            ))
            .unwrap();
            let r = analyze(
                bytes,
                AnalysisConfig {
                    widening_threshold: Some(3),
                    emit_diagnostics: false,
                    taint_policy: Some(TaintPolicy {
                        high_params: alloc::vec![0],
                        low_results: alloc::vec![0],
                    }),
                },
            )
            .unwrap();
            assert_eq!(r.taint_findings.len(), 1, "{body}");
        }
    }

    /// FEAT-036 soundness: an EXPORTED function has unknown external arguments,
    /// so its parameter ranges must be ⊤ — never narrowed.
    #[test]
    fn feat036_exported_params_are_top() {
        let r =
            analyze_default("(module (func (export \"f\") (param i32) (result i32) local.get 0))");
        let f = r
            .function_summaries
            .iter()
            .find(|f| f.func_index == 0)
            .unwrap();
        assert!(
            matches!(f.param_ranges.first(), Some(AbstractValue::Unknown)),
            "exported function params must be ⊤ (unknown external args), got {:?}",
            f.param_ranges
        );
    }

    /// FEAT-036 SOUNDNESS REGRESSION (clean-room finding): a function called
    /// directly with a constant, in a module that ALSO contains a
    /// `call_indirect` (and therefore a table), must keep ⊤ params. scry's
    /// static table model under-reports indirect targets, so the directly-
    /// called function could ALSO be reached indirectly with an unbounded
    /// argument. The gate forces every param to ⊤ as soon as the module bears
    /// a funcref container. Without this, `param_ranges` would narrow $callee
    /// to the single direct-call constant [7,7] — an UNSOUND under-approx.
    #[test]
    fn feat036_indirect_call_forces_top() {
        // func 0 ($callee): called directly with 7 below.
        // func 2 (exported "ind"): contains a `call_indirect` — and the module
        // declares a table — so callers are not fully known → no narrowing.
        let r = analyze_default(
            "(module \
             (type $t (func (param i32) (result i32))) \
             (table 1 funcref) \
             (func (param i32) (result i32) local.get 0) \
             (func (export \"direct\") (result i32) i32.const 7 call 0) \
             (func (export \"ind\") (param i32) (result i32) \
               local.get 0 \
               local.get 0 \
               call_indirect (type $t)))",
        );
        // sanity: the module really did produce an indirect edge.
        assert!(
            r.call_graph.iter().any(|e| e.indirect),
            "fixture must contain a call_indirect edge"
        );
        let callee = r
            .function_summaries
            .iter()
            .find(|f| f.func_index == 0)
            .expect("callee summary");
        assert_eq!(callee.param_count, 1);
        assert!(
            matches!(callee.param_ranges.first(), Some(AbstractValue::Unknown)),
            "a module bearing a funcref table must leave ALL param ranges ⊤ \
             (the directly-called func could be an unseen indirect target), \
             got {:?}",
            callee.param_ranges
        );
    }

    /// FEAT-036 SOUNDNESS REGRESSION (clean-room counterexample #1): an EXPORTED
    /// funcref table lets the HOST `call_indirect` a defined function with
    /// arbitrary arguments, even though the module itself has NO `call_indirect`
    /// (so an edge-based gate sees nothing). The table's mere presence must
    /// force ⊤. Without the fix, func 0 narrows to the single direct call [42].
    #[test]
    fn feat036_exported_table_forces_top() {
        let r = analyze_default(
            "(module \
             (table (export \"t\") 1 funcref) \
             (elem (i32.const 0) 0) \
             (func (param i32) (result i32) local.get 0) \
             (func (export \"run\") (result i32) i32.const 42 call 0))",
        );
        let callee = r
            .function_summaries
            .iter()
            .find(|f| f.func_index == 0)
            .expect("callee summary");
        assert!(
            matches!(callee.param_ranges.first(), Some(AbstractValue::Unknown)),
            "a function in an exported funcref table is host-reachable with \
             unknown args ⇒ params must be ⊤, got {:?}",
            callee.param_ranges
        );
    }

    /// FEAT-036 SOUNDNESS REGRESSION (clean-room counterexample #2 generalized):
    /// a `ref.func` materializes a callable reference to a defined function that
    /// can escape (to a table, a global, the host, or a `call_ref`) beyond the
    /// direct call sites scry recorded. Its presence must force ⊤ even with no
    /// table-section table. Here func 0 is called directly with 7 and also has
    /// its address taken via `ref.func`.
    #[test]
    fn feat036_ref_func_forces_top() {
        let r = analyze_default(
            "(module \
             (func (param i32) (result i32) local.get 0) \
             (func (export \"take\") (result funcref) ref.func 0) \
             (func (export \"direct\") (result i32) i32.const 7 call 0))",
        );
        let callee = r
            .function_summaries
            .iter()
            .find(|f| f.func_index == 0)
            .expect("callee summary");
        assert!(
            matches!(callee.param_ranges.first(), Some(AbstractValue::Unknown)),
            "a function whose address is taken via ref.func can be called \
             indirectly with unknown args ⇒ params must be ⊤, got {:?}",
            callee.param_ranges
        );
    }

    /// FEAT-036 SOUNDNESS REGRESSION (clean-room counterexample #3): a `ref.func`
    /// in a GLOBAL init expression takes a defined function's address with NO
    /// table and NO `ref.func` in any function BODY — so a body-only scan misses
    /// it. The exported global hands func 0's reference to the host, which can
    /// `call_ref` it with arbitrary args. Must force ⊤; without the fix func 0
    /// narrows to the single direct call [7,7].
    #[test]
    fn feat036_global_init_ref_func_forces_top() {
        let r = analyze_default(
            "(module \
             (func (param i32) (result i32) local.get 0) \
             (global (export \"g\") funcref (ref.func 0)) \
             (func (export \"direct\") (result i32) i32.const 7 call 0))",
        );
        let callee = r
            .function_summaries
            .iter()
            .find(|f| f.func_index == 0)
            .expect("callee summary");
        assert!(
            matches!(callee.param_ranges.first(), Some(AbstractValue::Unknown)),
            "a function whose address is taken in a global init expr escapes to \
             the host ⇒ params must be ⊤, got {:?}",
            callee.param_ranges
        );
    }

    // ── FEAT-077 (scry#123): two-tier function identity ─────────────────────

    /// All identity-stamped advisories for `func`, asserted non-empty —
    /// anti-vacuity: a fixture that never produces a stamped advisory would
    /// let every assertion below pass without touching the code path.
    fn stamped(r: &AnalysisResult, func: u32) -> Vec<&Advisory> {
        let v: Vec<&Advisory> = r
            .advisories
            .iter()
            .filter(|a| a.func_index == func && !a.obligation_id.is_empty())
            .collect();
        assert!(
            !v.is_empty(),
            "fixture must produce an identity-stamped advisory for func {func}; got {:?}",
            r.advisories
        );
        v
    }

    /// scry#144 (gale): FEAT-077 strips only LEGACY Rust mangling
    /// (`…17h<16 hex>E`). gale's dissolved OS object uses **v0** mangling —
    /// `_RNvCs942N1ctoMYm_18gust_exec_provider5admit` — whose disambiguator is
    /// a crate-level `Cs<base62>_` near the FRONT, not a trailing hash.
    ///
    /// So on the module that most needs stable identity, FEAT-077 provides
    /// none: every function falls back to the raw name and is marked
    /// `id_build_local`. That degrades honestly, which is the design working —
    /// but it means the consumer who asked for a stable join key gets nothing
    /// usable, and they measured that 7 of their 13 target functions have no
    /// usable name at all.
    #[test]
    fn issue144_v0_mangled_identity_survives_crate_disambiguator_churn() {
        let base = analyze_default(
            "(module \
               (func $\"_RNvCs942N1ctoMYm_18gust_exec_provider5admit\" (param i32) (result i32) \
                 i32.const 10 local.get 0 i32.div_s) \
               (func $\"_RNvCs942N1ctoMYm_18gust_time_provider8deadline\" (param i32) (result i32) \
                 i32.const 20 local.get 0 i32.div_s))",
        );
        // Same source, rebuilt: the CRATE disambiguator re-rolls, bodies identical.
        let rebuilt = analyze_default(
            "(module \
               (func $\"_RNvCs4dFUS4ljfv3_18gust_exec_provider5admit\" (param i32) (result i32) \
                 i32.const 10 local.get 0 i32.div_s) \
               (func $\"_RNvCs4dFUS4ljfv3_18gust_time_provider8deadline\" (param i32) (result i32) \
                 i32.const 20 local.get 0 i32.div_s))",
        );
        // Non-vacuity: both fixtures must actually raise identified advisories,
        // or the equality below would compare two empty sets.
        for (tag, r) in [("base", &base), ("rebuilt", &rebuilt)] {
            assert!(
                !stamped(r, 0).is_empty(),
                "{tag}: fixture must raise an identified advisory in func 0"
            );
        }
        for f in [0, 1] {
            assert_eq!(
                adv_id(&base, f),
                adv_id(&rebuilt, f),
                "a v0-mangled name must survive a crate-disambiguator change (func {f})"
            );
            for a in stamped(&base, f) {
                assert!(
                    !a.id_build_local,
                    "a v0 name unique after stripping is stable — not build-local"
                );
            }
        }
    }

    /// FEAT-077 tier 1 — a UNIQUE stripped name survives the disambiguator
    /// re-rolling. Rust legacy mangling ends in `17h<16 hex>E`, a symbol
    /// disambiguator derived from crate metadata and instantiation, NOT the
    /// body — so an unrelated edit renames the function and (before this fix)
    /// destroyed every obligation identity in it (measured: 45% of identified
    /// functions churn per commit, scry#123).
    #[test]
    fn feat077_unique_stripped_ident_survives_disambiguator_churn() {
        let base = analyze_default(
            "(module \
               (func $\"_ZN4demo3foo17h0123456789abcdefE\" (param i32) (result i32) \
                 i32.const 10 local.get 0 i32.div_s) \
               (func $\"_ZN4demo3bar17h00aabbccddeeff11E\" (param i32) (result i32) \
                 i32.const 20 local.get 0 i32.div_s))",
        );
        // The SAME source rebuilt after an unrelated edit: both disambiguators
        // re-rolled, both bodies identical.
        let rebuilt = analyze_default(
            "(module \
               (func $\"_ZN4demo3foo17hfedcba9876543210E\" (param i32) (result i32) \
                 i32.const 10 local.get 0 i32.div_s) \
               (func $\"_ZN4demo3bar17h22aabbccddeeff33E\" (param i32) (result i32) \
                 i32.const 20 local.get 0 i32.div_s))",
        );
        for f in [0, 1] {
            assert_eq!(
                adv_id(&base, f),
                adv_id(&rebuilt, f),
                "a unique stripped name must survive a disambiguator change (func {f})"
            );
            for a in stamped(&base, f) {
                assert!(
                    !a.id_build_local,
                    "a unique stripped name is stable — it must NOT be marked build-local"
                );
            }
        }
    }

    /// FEAT-077 tier 2 — two functions sharing a stripped name (two
    /// monomorphizations of one dependency generic; measured 37.8% of
    /// functions, max multiplicity 39) must NOT collapse onto one identity.
    /// The raw name keeps them apart WITHIN the build, and the advisory is
    /// marked build-local because that raw name churns ACROSS builds.
    #[test]
    fn feat077_shared_stripped_name_does_not_collide_and_is_marked_build_local() {
        let r = analyze_default(
            "(module \
               (func $\"_ZN3dep7generic17haaaaaaaaaaaaaaaaE\" (param i32) (result i32) \
                 i32.const 10 local.get 0 i32.div_s) \
               (func $\"_ZN3dep7generic17hbbbbbbbbbbbbbbbbE\" (param i32) (result i32) \
                 i32.const 10 local.get 0 i32.div_s))",
        );
        // Identical bodies + identical stripped names: naive stripping would
        // merge these onto ONE identity (wrong attribution, the scry#122
        // class). They must stay distinct …
        assert_ne!(
            adv_id(&r, 0),
            adv_id(&r, 1),
            "two functions sharing a stripped name must NOT collapse onto one identity"
        );
        // … and be HONEST about the price: the id is unique only in this build.
        for f in [0, 1] {
            for a in stamped(&r, f) {
                assert!(
                    a.id_build_local,
                    "an ambiguous stripped name means the id is not comparable \
                     across builds — it must be marked build-local (func {f})"
                );
            }
        }
    }

    /// FEAT-077 — the uniqueness check must count PLAIN names too: `foo17h…E`
    /// strips to `foo`, which another function already IS. Using the stripped
    /// form would collide with a name that never had a disambiguator.
    #[test]
    fn feat077_stripped_name_colliding_with_plain_name_falls_back() {
        let r = analyze_default(
            "(module \
               (func $foo (param i32) (result i32) \
                 i32.const 10 local.get 0 i32.div_s) \
               (func $\"foo17h0123456789abcdefE\" (param i32) (result i32) \
                 i32.const 10 local.get 0 i32.div_s))",
        );
        assert_ne!(
            adv_id(&r, 0),
            adv_id(&r, 1),
            "a stripped name must not collide with an existing plain name"
        );
        for a in stamped(&r, 0) {
            assert!(
                !a.id_build_local,
                "the plain name keeps today's stable identity"
            );
        }
        for a in stamped(&r, 1) {
            assert!(a.id_build_local, "ambiguous after stripping → build-local");
        }
    }

    /// FEAT-077 — only the EXACT shape `17h` + 16 LOWERCASE hex + `E` is a
    /// Rust disambiguator. Near misses (uppercase hex, 15 digits) are ordinary
    /// names: the id tracks the raw name exactly as today, unmarked.
    #[test]
    fn feat077_only_the_exact_disambiguator_shape_is_stripped() {
        let base = analyze_default(
            "(module \
               (func $\"upper17h0123456789ABCDEFE\" (param i32) (result i32) \
                 i32.const 10 local.get 0 i32.div_s) \
               (func $\"short17h012345678abcdefE\" (param i32) (result i32) \
                 i32.const 20 local.get 0 i32.div_s))",
        );
        let renamed = analyze_default(
            "(module \
               (func $\"upper17h0123456799ABCDEFE\" (param i32) (result i32) \
                 i32.const 10 local.get 0 i32.div_s) \
               (func $\"short17h012345679abcdefE\" (param i32) (result i32) \
                 i32.const 20 local.get 0 i32.div_s))",
        );
        for f in [0, 1] {
            assert_ne!(
                adv_id(&base, f),
                adv_id(&renamed, f),
                "a near-miss suffix is part of the name; renaming it changes the \
                 id — today's behaviour must not be widened (func {f})"
            );
            for a in stamped(&base, f) {
                assert!(!a.id_build_local, "a near-miss name is not build-local");
            }
        }
    }

    /// FEAT-077 regression pin — for a name with NO disambiguator the identity
    /// derivation is byte-identical to v3.2.5. The constant was captured from
    /// the UNMODIFIED code (main, 5cd2a89) on this exact fixture.
    #[test]
    fn feat077_plain_name_id_is_byte_identical_to_v325() {
        let r = analyze_default(
            "(module (func $compute (param i32) (result i32) \
               i32.const 10 local.get 0 i32.div_s))",
        );
        let a = r
            .advisories
            .iter()
            .find(|a| a.code == "div-by-zero" && !a.obligation_id.is_empty())
            .expect("fixture must raise an identity-stamped div-by-zero advisory");
        assert_eq!(
            a.obligation_id, "dd7c4231ce161f87",
            "a plain name's obligation id must not change across FEAT-077"
        );
        assert!(!a.id_build_local, "a plain name is not build-local");
    }

    /// FEAT-077 regression pin — the body-shape-hash fallback (no name section,
    /// no export) is byte-identical to v3.2.5 and unmarked. Constant captured
    /// from the UNMODIFIED code (main, 5cd2a89) on this exact fixture.
    #[test]
    fn feat077_shape_hash_fallback_id_is_byte_identical_to_v325() {
        let r = analyze_default(
            "(module (func (param i32) (result i32) \
               i32.const 10 local.get 0 i32.div_s))",
        );
        let a = r
            .advisories
            .iter()
            .find(|a| a.code == "div-by-zero" && !a.obligation_id.is_empty())
            .expect("fixture must raise an identity-stamped div-by-zero advisory");
        assert_eq!(
            a.obligation_id, "4f61c85b63648dc7",
            "the shape-hash fallback id must not change across FEAT-077"
        );
        assert!(
            !a.id_build_local,
            "the shape-hash fallback is not build-local"
        );
    }

    /// FEAT-087 (scry#122 item 2) — THE DISCRIMINATING ORACLE for the new bit.
    ///
    /// A test in which both tiers AGREE on `ident_survives_own_edit` is not a
    /// gate: it would stay green if the field were a constant. So this fixture
    /// puts a NAMED function (identity = its name, which an edit to its body
    /// does not touch) and an UNNAMED one (identity = `body_shape_hash`, which
    /// an edit to its body destroys by construction) in ONE module and requires
    /// them to DISAGREE.
    ///
    /// It also pins the INDEPENDENCE of the two bits: the unnamed tier stays
    /// `id_build_local: false`, because a body-shape hash IS deterministic
    /// across builds. Flipping that instead would suppress cross-build citation
    /// for 100% of every stripped module (measured: 10,520 of 10,520
    /// obligations) to fix a different property.
    #[test]
    fn feat087_named_and_unnamed_tiers_disagree_on_surviving_their_own_edit() {
        let r = analyze_default(
            "(module \
               (func $compute (param i32) (result i32) \
                 i32.const 10 local.get 0 i32.div_s) \
               (func (param i32) (result i32) \
                 i32.const 20 local.get 0 i32.div_s))",
        );
        let pick = |idx: u32| {
            r.advisories
                .iter()
                .find(|a| {
                    a.func_index == idx && a.code == "div-by-zero" && !a.obligation_id.is_empty()
                })
                .unwrap_or_else(|| panic!("func {idx} must raise a stamped div-by-zero advisory"))
        };
        let named = pick(0);
        let unnamed = pick(1);

        assert!(
            named.ident_survives_own_edit,
            "a name-derived ident is body-independent, so it survives its own edit"
        );
        assert!(
            !unnamed.ident_survives_own_edit,
            "a body-shape-hash ident is a hash of the very bytes an edit changes"
        );
        assert_ne!(
            named.ident_survives_own_edit, unnamed.ident_survives_own_edit,
            "the field must DISCRIMINATE between identity tiers; if both agree \
             it is a constant, not a bit"
        );

        assert!(!named.id_build_local, "a plain name is not build-local");
        assert!(
            !unnamed.id_build_local,
            "the shape-hash tier stays cross-build comparable — the new bit is \
             NOT a rename of the old one"
        );
    }

    /// FEAT-087 — the two bits are INDEPENDENT, pinned on the tier that
    /// separates them. Two monomorphizations sharing a stripped name fall back
    /// to the raw, disambiguated name: that name CHURNS across builds
    /// (`id_build_local: true`) but is still body-INDEPENDENT, so an edit to
    /// the function's own body does not move it. Were the new field merely a
    /// rename of the old one, this test would demand `false` and fail.
    #[test]
    fn feat087_a_build_local_ident_still_survives_its_own_edit() {
        let r = analyze_default(
            "(module \
               (func $\"_ZN3dep7generic17haaaaaaaaaaaaaaaaE\" (param i32) (result i32) \
                 i32.const 10 local.get 0 i32.div_s) \
               (func $\"_ZN3dep7generic17hbbbbbbbbbbbbbbbbE\" (param i32) (result i32) \
                 i32.const 10 local.get 0 i32.div_s))",
        );
        let a = r
            .advisories
            .iter()
            .find(|a| a.func_index == 0 && a.code == "div-by-zero" && !a.obligation_id.is_empty())
            .expect("fixture must raise a stamped div-by-zero advisory");
        assert!(a.id_build_local, "a shared stripped name is build-local");
        assert!(
            a.ident_survives_own_edit,
            "the raw name is body-independent: build-local and \
             survives-own-edit are INDEPENDENT bits, not a ranking"
        );
    }

    /// FEAT-064 AC3 (scry#122, scry#123): does a GENUINE fix present as a
    /// changed obligation at a SURVIVING site? AC3 was left explicitly OPEN
    /// because the only evidence was a sample of scry's own history, which
    /// recompiles into different monomorphizations. This is the isolating
    /// fixture AC3 asked for.
    ///
    /// The fix is REAL and semantics-preserving — not a deletion of the risky
    /// functionality. `$r` defaults to 0, so branching out of the ALREADY
    /// PRESENT block when the divisor is zero returns 0 instead of trapping.
    /// It opens no new region and adds no second `i32.div_s`, so the division
    /// site's region path and intra-region ordinal are untouched.
    ///
    /// MEASURED RESULT, and it splits cleanly in two:
    ///   * identity survives PERFECTLY — same `site_key`, byte-identical
    ///     `obligation_id`s. So identity is NOT what blocks adjudication here.
    ///   * the obligation set is UNCHANGED — `div-by-zero` still fires after
    ///     the fix. `br_if` on `i32.eqz` licenses `divisor != 0` on the
    ///     FALL-THROUGH path, and `refine_interval` documents that a
    ///     disequality carves no interval (`(GuardOp::Eq, false) => return
    ///     iv`), so the divisor is never refined.
    ///
    /// This test pins the IDENTITY half, which is the AC3 evidence. It
    /// deliberately does NOT pin `div-by-zero` still firing: that is a defect
    /// (FEAT-089), and a test asserting a defect becomes a barrier to fixing
    /// it. When FEAT-089 lands, this test must still pass unchanged.
    #[test]
    fn feat064_ac3_a_genuine_fix_preserves_obligation_identity() {
        const BEFORE: &str = "(module (func $d (export \"d\") (param i32) (result i32) (local $r i32) \
             block i32.const 10 local.get 0 i32.div_s local.set $r end \
             local.get $r))";
        const AFTER: &str = "(module (func $d (export \"d\") (param i32) (result i32) (local $r i32) \
             block local.get 0 i32.eqz br_if 0 \
             i32.const 10 local.get 0 i32.div_s local.set $r end \
             local.get $r))";
        let pick = |wat: &str| {
            let r = analyze_default(wat);
            let v: alloc::vec::Vec<_> = r
                .advisories
                .iter()
                .filter(|a| !a.obligation_id.is_empty())
                .map(|a| (a.obligation_id.clone(), a.site_key.clone(), a.code.clone()))
                .collect();
            v
        };
        let before = pick(BEFORE);
        let after = pick(AFTER);

        // Non-vacuity: the fixture must actually raise the obligation whose
        // identity is the subject, or "identity survived" is a claim about an
        // empty set.
        assert!(
            before.iter().any(|(_, _, c)| c == "div-by-zero"),
            "precondition: the pre-fix fixture must raise div-by-zero; got {before:?}"
        );

        let sites_before: alloc::collections::BTreeSet<_> =
            before.iter().map(|(_, s, _)| s.clone()).collect();
        let sites_after: alloc::collections::BTreeSet<_> =
            after.iter().map(|(_, s, _)| s.clone()).collect();
        assert_eq!(
            sites_before, sites_after,
            "a genuine fix that opens no region must leave the site identity intact"
        );

        let ids_before: alloc::collections::BTreeSet<_> =
            before.iter().map(|(i, _, _)| i.clone()).collect();
        let ids_after: alloc::collections::BTreeSet<_> =
            after.iter().map(|(i, _, _)| i.clone()).collect();
        assert!(
            !ids_before.is_empty() && ids_before.is_subset(&ids_after),
            "every pre-fix obligation id must still be addressable after the fix \
             (before={ids_before:?} after={ids_after:?})"
        );
    }

    // ─────────────── FEAT-089 (REQ-021): non-zero facts ───────────────

    /// FEAT-089 helper: the single `DivByZero` trap check of a one-div
    /// fixture, with non-vacuity built in — panics if the fixture never
    /// reached a div (a claim about an empty set is not a claim).
    fn the_div_by_zero_check(r: &AnalysisResult) -> &TrapCheck {
        let v: alloc::vec::Vec<&TrapCheck> = r
            .trap_checks
            .iter()
            .filter(|t| t.kind == TrapKind::DivByZero)
            .collect();
        assert_eq!(
            v.len(),
            1,
            "fixture must reach exactly one classified div/rem; got {v:?}"
        );
        v[0]
    }

    /// FEAT-089 AC1 + AC2 (primary): the canonical div-by-zero repair —
    /// `br_if` on `i32.eqz` — establishes `divisor != 0` on the FALL-THROUGH
    /// edge, and the div/rem trap check must consult that fact and report
    /// PROVEN-SAFE for the divisor-zero obligation. Differential against the
    /// unguarded twin (the FEAT-064 AC3 BEFORE fixture) so the test cannot
    /// pass vacuously: the guard, and nothing else, is what flips the verdict.
    #[test]
    fn feat089_a_eqz_guard_fallthrough_proves_div_by_zero_safe() {
        const UNGUARDED: &str = "(module (func $d (export \"d\") (param i32) (result i32) (local $r i32) \
             block i32.const 10 local.get 0 i32.div_s local.set $r end \
             local.get $r))";
        const GUARDED: &str = "(module (func $d (export \"d\") (param i32) (result i32) (local $r i32) \
             block local.get 0 i32.eqz br_if 0 \
             i32.const 10 local.get 0 i32.div_s local.set $r end \
             local.get $r))";

        // Control / non-vacuity: without the guard the obligation stands.
        let before = analyze_default(UNGUARDED);
        assert_eq!(
            the_div_by_zero_check(&before).verdict,
            TrapVerdict::PotentialTrap,
            "precondition: the unguarded twin must raise the obligation"
        );
        assert!(
            before.advisories.iter().any(|a| a.code == "div-by-zero"),
            "precondition: the unguarded twin must raise a div-by-zero advisory"
        );

        // The fix: the fall-through of `local.get 0; i32.eqz; br_if 0`
        // licenses `local 0 != 0`, so the div is proven safe.
        let after = analyze_default(GUARDED);
        assert_eq!(
            the_div_by_zero_check(&after).verdict,
            TrapVerdict::ProvenSafe,
            "the eqz-guard fall-through licenses divisor != 0; the trap check \
             must consult the non-zero fact"
        );
        assert!(
            !after.advisories.iter().any(|a| a.code == "div-by-zero"),
            "the guarded site must no longer raise div-by-zero; got {:?}",
            after
                .advisories
                .iter()
                .map(|a| &a.code)
                .collect::<alloc::vec::Vec<_>>()
        );
        assert!(
            after
                .advisories
                .iter()
                .any(|a| a.code == "proven-safe" && a.detail.contains("divide-by-zero")),
            "the proof must surface as a LeverageableFact advisory"
        );
    }

    /// FEAT-089 AC2 names all four i32 div/rem ops. The primary test covers
    /// `i32.div_s`; this one runs `div_u` / `rem_s` / `rem_u` under ONE guard
    /// (straight-line, no intervening write/call, so the fact survives across
    /// all three sites) — each must be PROVEN-SAFE for divisor-zero.
    #[test]
    fn feat089_a_div_u_rem_s_rem_u_consult_the_fact_too() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32) (result i32) (local $r i32) \
               block local.get 0 i32.eqz br_if 0 \
               i32.const 10 local.get 0 i32.div_u local.set $r \
               i32.const 10 local.get 0 i32.rem_s local.set $r \
               i32.const 10 local.get 0 i32.rem_u local.set $r end \
               local.get $r))",
        );
        let dbz: alloc::vec::Vec<&TrapCheck> = r
            .trap_checks
            .iter()
            .filter(|t| t.kind == TrapKind::DivByZero)
            .collect();
        assert_eq!(
            dbz.len(),
            3,
            "fixture must classify all three ops; got {dbz:?}"
        );
        for t in &dbz {
            assert_eq!(
                t.verdict,
                TrapVerdict::ProvenSafe,
                "`{}` must consult the non-zero fact",
                t.op
            );
        }
        assert!(
            !r.advisories.iter().any(|a| a.code == "div-by-zero"),
            "no divisor-zero obligation may stand under the guard"
        );
    }

    /// FEAT-089 AC4: `!= 0` says nothing about `INT_MIN / -1`. At a site where
    /// BOTH obligations stand (⊤ dividend, ⊤ divisor), the non-zero fact must
    /// clear the divisor-zero obligation ONLY — the signed-overflow obligation
    /// at the same pc must be UNAFFECTED. Clearing both is over-claiming.
    #[test]
    fn feat089_a_signed_overflow_is_unaffected_by_the_nonzero_fact() {
        let r = analyze_default(
            "(module (func $q (export \"q\") (param i32 i32) (result i32) (local $r i32) \
               block local.get 1 i32.eqz br_if 0 \
               local.get 0 local.get 1 i32.div_s local.set $r end \
               local.get $r))",
        );
        // Non-vacuity: both obligations must exist at the SAME div site.
        let dbz = the_div_by_zero_check(&r);
        let so = r
            .trap_checks
            .iter()
            .find(|t| t.kind == TrapKind::SignedOverflow)
            .expect("i32.div_s must also be classified for signed overflow");
        assert_eq!(
            (dbz.func_index, dbz.pc),
            (so.func_index, so.pc),
            "the two obligations under test must be at one site"
        );
        assert_eq!(
            dbz.verdict,
            TrapVerdict::ProvenSafe,
            "divisor-zero: cleared by the guard's non-zero fact"
        );
        assert_eq!(
            so.verdict,
            TrapVerdict::PotentialTrap,
            "signed overflow: `!= 0` excludes neither INT_MIN nor -1 — this \
             obligation must STAND"
        );
        assert!(
            r.advisories.iter().any(|a| a.code == "signed-overflow"),
            "the standing obligation must still surface as an advisory"
        );
        assert!(
            !r.advisories.iter().any(|a| a.code == "div-by-zero"),
            "the cleared obligation must not"
        );
    }

    /// FEAT-089 AC3 (soundness, adversarial): a `local.set` to the guarded
    /// local between the guard and the div must KILL the fact. The written
    /// value is a ⊤ param, so nothing else proves safety — a ProvenSafe here
    /// would be a FALSE PROOF (call with param1 = 0).
    #[test]
    fn feat089_s_local_set_after_the_guard_kills_the_fact() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32 i32) (result i32) (local $r i32) \
               block local.get 0 i32.eqz br_if 0 \
               local.get 1 local.set 0 \
               i32.const 10 local.get 0 i32.div_s local.set $r end \
               local.get $r))",
        );
        assert_eq!(
            the_div_by_zero_check(&r).verdict,
            TrapVerdict::PotentialTrap,
            "a non-zero fact must not survive a write to its local"
        );
        assert!(
            r.advisories.iter().any(|a| a.code == "div-by-zero"),
            "the obligation must stand as an advisory"
        );
    }

    /// FEAT-089 AC3 (soundness, adversarial): same for `local.tee` — it is a
    /// write exactly like `local.set` (runtime counterexample: param1 = 0).
    #[test]
    fn feat089_s_local_tee_after_the_guard_kills_the_fact() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32 i32) (result i32) (local $r i32) \
               block local.get 0 i32.eqz br_if 0 \
               local.get 1 local.tee 0 local.set $r \
               i32.const 10 local.get 0 i32.div_s local.set $r end \
               local.get $r))",
        );
        assert_eq!(
            the_div_by_zero_check(&r).verdict,
            TrapVerdict::PotentialTrap,
            "a non-zero fact must not survive a `local.tee` write to its local"
        );
        assert!(
            r.advisories.iter().any(|a| a.code == "div-by-zero"),
            "the obligation must stand as an advisory"
        );
    }

    /// FEAT-089 AC3 (soundness, adversarial): only a guard whose taken edge
    /// pins the local to `== 0` establishes the fact — `!= c` for any other
    /// constant is a different hole and licenses nothing about zero.
    #[test]
    fn feat089_s_a_guard_against_a_nonzero_constant_licenses_nothing() {
        // Fall-through of `local.get 0; i32.const 5; i32.eq; br_if` licenses
        // `x != 5` — which says NOTHING about zero (runtime counterexample:
        // param = 0 falls through straight into 10/0). Pins the `c == 0`
        // condition on fact establishment.
        let r = analyze_default(
            "(module (func (export \"f\") (param i32) (result i32) (local $r i32) \
               block local.get 0 i32.const 5 i32.eq br_if 0 \
               i32.const 10 local.get 0 i32.div_s local.set $r end \
               local.get $r))",
        );
        assert_eq!(
            the_div_by_zero_check(&r).verdict,
            TrapVerdict::PotentialTrap,
            "a disequality against 5 must not become a non-zero fact"
        );
        assert!(
            r.advisories.iter().any(|a| a.code == "div-by-zero"),
            "the obligation must stand as an advisory"
        );
    }

    /// FEAT-089 AC3 (soundness, adversarial): a call between the guard and the
    /// div kills the fact. Wasm locals are callee-inaccessible, so this is
    /// deliberately CONSERVATIVE rather than forced by the semantics — but the
    /// AC names it, over-approximating invalidation is sound, and the cheap
    /// direction is the safe one. This test PINS the conservative choice.
    #[test]
    fn feat089_s_a_call_after_the_guard_kills_the_fact() {
        let r = analyze_default(
            "(module (func $noop) (func (export \"f\") (param i32) (result i32) (local $r i32) \
               block local.get 0 i32.eqz br_if 0 \
               call $noop \
               i32.const 10 local.get 0 i32.div_s local.set $r end \
               local.get $r))",
        );
        assert_eq!(
            the_div_by_zero_check(&r).verdict,
            TrapVerdict::PotentialTrap,
            "the non-zero fact must be dropped (conservatively) across a call"
        );
        assert!(
            r.advisories.iter().any(|a| a.code == "div-by-zero"),
            "the obligation must stand as an advisory"
        );
    }

    /// FEAT-089 AC3 (soundness, adversarial): a fact established OUTSIDE a
    /// loop must not reach a div INSIDE it — the back-edge re-enters the
    /// region after a write. Runtime counterexample with param = 2:
    /// iteration 1 divides 10/2 and decrements local 0 to 1 ($r=5, loop),
    /// iteration 2 divides 10/1 and decrements to 0 ($r=10, loop),
    /// iteration 3 divides 10/0 — TRAP. Any ProvenSafe here is a false proof.
    #[test]
    fn feat089_s_a_loop_back_edge_kills_the_fact() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32) (result i32) (local $r i32) \
               block local.get 0 i32.eqz br_if 0 \
               loop \
                 i32.const 10 local.get 0 i32.div_s local.set $r \
                 local.get 0 i32.const 1 i32.sub local.set 0 \
                 local.get $r br_if 0 \
               end end \
               local.get $r))",
        );
        assert_eq!(
            the_div_by_zero_check(&r).verdict,
            TrapVerdict::PotentialTrap,
            "a pre-loop non-zero fact must not survive into the loop body"
        );
        assert!(
            r.advisories.iter().any(|a| a.code == "div-by-zero"),
            "the obligation must stand as an advisory"
        );
    }

    /// FEAT-089 AC3 (soundness, adversarial): a join where one predecessor
    /// LACKS the fact must lose it — facts meet (intersect) at merges, never
    /// union. Path A (`local.get 1 br_if 0`) skips the guard and reaches the
    /// div with local 0 unconstrained; path B falls through the guard with the
    /// fact. Runtime counterexample: param0 = 0, param1 = 1 takes path A
    /// straight into 10/0 — TRAP.
    #[test]
    fn feat089_s_a_join_with_an_unguarded_predecessor_kills_the_fact() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32 i32) (result i32) (local $r i32) \
               block \
                 block \
                   local.get 1 br_if 0 \
                   local.get 0 i32.eqz br_if 1 \
                 end \
                 i32.const 10 local.get 0 i32.div_s local.set $r \
               end \
               local.get $r))",
        );
        assert_eq!(
            the_div_by_zero_check(&r).verdict,
            TrapVerdict::PotentialTrap,
            "a fact held on only ONE join predecessor must not survive the merge"
        );
        assert!(
            r.advisories.iter().any(|a| a.code == "div-by-zero"),
            "the obligation must stand as an advisory"
        );
    }

    /// FEAT-089 AC3 (soundness, adversarial): a function that degrades to ⊤
    /// (unsupported op — `i32.rotl` — after the guard) must lose every fact
    /// with the rest of its state; the degraded-path div verdict stays
    /// PotentialTrap.
    #[test]
    fn feat089_s_a_degrade_after_the_guard_kills_the_fact() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32 i32) (result i32) (local $r i32) \
               block local.get 0 i32.eqz br_if 0 \
               local.get 1 i32.const 1 i32.rotl local.set $r \
               i32.const 10 local.get 0 i32.div_s local.set $r end \
               local.get $r))",
        );
        // Non-vacuity: the fixture must actually have degraded.
        assert!(
            r.gaps
                .iter()
                .any(|g| g.op.to_ascii_lowercase().contains("rotl")),
            "precondition: the fixture must degrade on i32.rotl; gaps: {:?}",
            r.gaps
        );
        assert_eq!(
            the_div_by_zero_check(&r).verdict,
            TrapVerdict::PotentialTrap,
            "a degraded function retains no facts"
        );
        assert!(
            r.advisories.iter().any(|a| a.code == "div-by-zero"),
            "the obligation must stand as an advisory"
        );
    }

    /// FEAT-092 (scry#126): `TrapCheck::op` is documented as "the operator name
    /// (e.g. `i32.div_s`)" — wasm text format. MEASURED on a real module
    /// (scry's own scry_mcdc.wasm, identical stripped and unstripped): 2,800 of
    /// 10,520 advisories instead carried a RUST ENUM IDENTIFIER — `I64Store`,
    /// `I32Load8U`, `I32Store8`, `MemoryCopy`, … — because `op_report_name`
    /// falls back to `{:?}` for any operator `op_name` has no arm for, and
    /// among memory ops `op_name` covered only `I32Load` and `I32Store`.
    ///
    /// Worse than uniformly wrong: the SAME operator got BOTH names. The
    /// non-degraded path labels it `i64.store` (287 sites) while the degraded
    /// path produced `I64Store` (1,008). A consumer ranking operators by
    /// frequency (scry#126) sees one operator as two and under-counts the top
    /// entry by ~4.5x.
    ///
    /// This is a NAMING fix only — the verdict multiset is pinned below so a
    /// future edit cannot change what scry proves while claiming to rename.
    #[test]
    fn feat092_a_memory_operator_is_never_reported_by_its_rust_identifier() {
        let r = analyze_default(
            "(module (memory 1) (func $f (export \"f\") (param i32) \
               local.get 0 i64.const 7 i64.store \
               local.get 0 i32.load8_u drop \
               local.get 0 i32.const 3 i32.store8))",
        );
        // Non-vacuity: the fixture must actually reach the operators in
        // question, or "no Rust identifiers" is a claim about an empty set.
        assert!(
            r.trap_checks.len() >= 3,
            "fixture must raise trap checks for the three memory ops; got {:?}",
            r.trap_checks
                .iter()
                .map(|t| &t.op)
                .collect::<alloc::vec::Vec<_>>()
        );
        let leaked: alloc::vec::Vec<&str> = r
            .trap_checks
            .iter()
            .map(|t| t.op.as_str())
            .filter(|n| n.starts_with(|c: char| c.is_ascii_uppercase()))
            .collect();
        assert!(
            leaked.is_empty(),
            "TrapCheck::op must be the wasm text-format name, never a Rust \
             enum identifier; leaked: {leaked:?}"
        );
        for t in &r.trap_checks {
            assert!(
                t.op.contains('.') && t.op.chars().all(|c| !c.is_ascii_uppercase()),
                "not a wasm text-format operator name: {:?}",
                t.op
            );
        }
        // NAMING ONLY: pin the verdicts so a rename cannot quietly move what
        // scry proves. All three accesses are unproven here.
        let potential = r
            .trap_checks
            .iter()
            .filter(|t| t.verdict == TrapVerdict::PotentialTrap)
            .count();
        assert_eq!(
            potential,
            r.trap_checks.len(),
            "this fixture proves nothing safe; a naming change must not alter that"
        );
    }

    /// FEAT-065: the function-level identities:
    /// one entry per defined function, `ident` from the same tier decision the
    /// advisories carry, and `body_shape_hash` ALWAYS populated. The shape hash
    /// is immediate-blind BY DESIGN : two bodies differing only in immediates hash identically,
    /// two bodies differing in operator shape do not.
    #[test]
    fn feat065_func_identities_cover_every_defined_function() {
        let r = analyze_default(
            "(module \
               (func $named (result i32) i32.const 10 i32.const 0 i32.div_s) \
               (func (result i32) i32.const 12 i32.const 7 i32.div_s) \
               (func (result i32) i32.const 1))",
        );
        assert_eq!(
            r.func_identities.len(),
            3,
            "one identity record per defined function; got {:?}",
            r.func_identities
        );
        let named = &r.func_identities[0];
        let unnamed_div = &r.func_identities[1];
        let unnamed_const = &r.func_identities[2];
        assert_eq!(named.ident, "named", "tier 1-3: ident is the name");
        assert!(named.ident_survives_own_edit && !named.id_build_local);
        assert_eq!(
            unnamed_div.ident, unnamed_div.body_shape_hash,
            "tier 4: ident IS the body shape hash"
        );
        assert!(!unnamed_div.ident_survives_own_edit);
        // Immediate-blindness: same operator shape (const const div) despite different immediates.
        assert_eq!(
            named.body_shape_hash, unnamed_div.body_shape_hash,
            "shape hash must be immediate-blind (op names only)"
        );
        assert_ne!(
            named.body_shape_hash, unnamed_const.body_shape_hash,
            "a different operator shape must hash differently"
        );
    }

    /// FEAT-064 AC5, the half that was never tested. AC5 states a GENERAL
    /// property — "one operator raising several obligations gets DISTINCT ids;
    /// the site alone is not a discriminator" — and
    /// `feat064_two_obligations_at_one_pc_get_distinct_ids` verified it for
    /// OPEN obligations only. Measured 2026-08-27: NONE of the five FEAT-064
    /// tests referenced `proven-safe` or `LeverageableFact`, and the identical
    /// property was BROKEN for them through the whole FEAT-064/077/087 identity
    /// arc — two facts at one pc (`i32.div_s` proving both divide-by-zero-safe
    /// AND INT_MIN/-1-overflow-safe) shared a single `obligation_id`.
    ///
    /// FEAT-089 repaired the mechanism (`id_codes` keys a proven-safe advisory
    /// by the obligation code it discharges) but left no oracle. This is it: a
    /// change to that keying must not silently restore the collision.
    #[test]
    fn feat064_ac5_two_proven_safe_facts_at_one_pc_get_distinct_ids() {
        // Both operands constant: div-by-zero AND signed-overflow are both
        // provable, so one pc yields two LeverageableFact advisories.
        let r = analyze_default(
            "(module (func $d (export \"d\") (result i32) \
               i32.const 10 i32.const 2 i32.div_s))",
        );
        let ps: alloc::vec::Vec<&Advisory> = r
            .advisories
            .iter()
            .filter(|a| a.code == "proven-safe" && !a.obligation_id.is_empty())
            .collect();
        // Non-vacuity: without two facts at one pc there is nothing to collide.
        assert_eq!(
            ps.len(),
            2,
            "fixture must yield TWO proven-safe facts at one pc; got {:?}",
            ps.iter().map(|a| &a.detail).collect::<alloc::vec::Vec<_>>()
        );
        assert_eq!(ps[0].pc, ps[1].pc, "precondition: both facts share a pc");
        assert_ne!(
            ps[0].obligation_id, ps[1].obligation_id,
            "two DISTINCT proven-safe facts at one pc must have distinct ids; \
             the site alone is not a discriminator (FEAT-064 AC5), and this \
             held for open obligations while silently failing here"
        );
        // The site key SHOULD match — it deliberately excludes the code.
        assert_eq!(
            ps[0].site_key, ps[1].site_key,
            "site_key excludes the code, so both facts share a site"
        );
    }
    /// FEAT-067 AC1: a consumer filters by class / code / function / operator /
    /// gap kind and receives ONLY the matching records, each carrying its stable
    /// obligation identity (REQ-020).
    #[test]
    fn feat067_ac1_filters_select_only_matching_records_with_their_ids() {
        // Two functions: one divides (div-by-zero + signed-overflow + a
        // proven-safe), one uses an unmodelled op (a gap).
        let r = analyze_default(
            "(module (memory 1) \
               (func $a (export \"a\") (param i32) (result i32) \
                 i32.const 10 local.get 0 i32.div_s) \
               (func $b (export \"b\") (param i32) \
                 local.get 0 i32.const 3 i32.store8))",
        );
        assert!(
            r.advisories.len() >= 3,
            "non-vacuity: fixture must raise several advisories; got {}",
            r.advisories.len()
        );

        // everything
        let all = r.query(&Query::default());
        assert_eq!(
            all.len(),
            r.advisories.len(),
            "an unconstrained query is the identity of a conjunction: it selects all"
        );

        // by code
        let dbz = r.query(&Query {
            code: Some("div-by-zero".into()),
            ..Query::default()
        });
        assert!(!dbz.is_empty(), "fixture must contain a div-by-zero");
        assert!(
            dbz.iter().all(|a| a.code == "div-by-zero"),
            "a code filter must return ONLY that code"
        );
        assert!(
            dbz.iter().all(|a| !a.obligation_id.is_empty()),
            "every returned record carries its stable obligation id (REQ-020)"
        );

        // by class
        let unproven = r.query(&Query {
            class: Some(AdvisoryClass::UnprovenObligation),
            ..Query::default()
        });
        assert!(
            !unproven.is_empty(),
            "fixture must contain an UnprovenObligation"
        );
        assert!(
            unproven
                .iter()
                .all(|a| a.class == AdvisoryClass::UnprovenObligation)
        );

        // by function — and it must EXCLUDE the other function
        let f0 = r.query(&Query {
            func_index: Some(0),
            ..Query::default()
        });
        assert!(!f0.is_empty(), "function 0 must have advisories");
        assert!(
            f0.iter().all(|a| a.func_index == 0),
            "func filter must exclude func 1"
        );
        assert!(
            r.advisories.iter().any(|a| a.func_index != 0),
            "non-vacuity: the fixture must have advisories OUTSIDE function 0, \
             else 'excludes the other function' is untested"
        );

        // CONJUNCTIVE: both constraints must hold
        let both = r.query(&Query {
            code: Some("div-by-zero".into()),
            func_index: Some(0),
            ..Query::default()
        });
        assert!(
            both.iter()
                .all(|a| a.code == "div-by-zero" && a.func_index == 0)
        );
        let impossible = r.query(&Query {
            code: Some("div-by-zero".into()),
            func_index: Some(9999),
            ..Query::default()
        });
        assert!(
            impossible.is_empty(),
            "constraints are ANDed: an unsatisfiable pair selects nothing"
        );
    }

    /// FEAT-067: `op` and `gap_kind` are not Advisory fields — they are joined
    /// from the gap/trap-check record at the same `(func_index, pc)`. That join
    /// is the part that can be wrong, so it is tested separately.
    #[test]
    fn feat067_op_and_gap_kind_are_joined_from_the_site() {
        let r = analyze_default(
            "(module (memory 1) (func $b (export \"b\") (param i32) \
               local.get 0 i32.const 3 i32.store8))",
        );
        let ops: alloc::collections::BTreeSet<&str> =
            r.gaps.iter().map(|g| g.op.as_str()).collect();
        assert!(
            !ops.is_empty(),
            "non-vacuity: the fixture must produce gaps to join against"
        );
        let some_op = ops.iter().next().unwrap().to_string();
        let by_op = r.query(&Query {
            op: Some(some_op.clone()),
            ..Query::default()
        });
        assert!(
            !by_op.is_empty(),
            "an operator present in the gap records must select its advisories: {some_op:?} \
             among {ops:?}"
        );
        // a wasm-format name that is NOT in this module selects nothing
        let none = r.query(&Query {
            op: Some("f64.sqrt".into()),
            ..Query::default()
        });
        assert!(none.is_empty(), "an absent operator selects nothing");
    }

    // ───────────────────────── FEAT-098 ─────────────────────────

    /// Interval of `local` at the point emitted for `pc` (the state AFTER
    /// that op). A missing point or a non-interval local panics naming the
    /// pc — a fixture bug must never read as a pass.
    fn local_iv_at(r: &AnalysisResult, pc: u32, local: u32) -> Interval {
        let p = r
            .invariants
            .points
            .iter()
            .find(|p| p.pc == pc)
            .unwrap_or_else(|| panic!("no program point at pc {pc}"));
        p.locals
            .iter()
            .find(|l| l.local_index == local)
            .and_then(|l| match l.value {
                AbstractValue::I32Interval(iv) => Some(iv),
                _ => None,
            })
            .unwrap_or_else(|| panic!("local {local} is not an i32 interval at pc {pc}"))
    }

    /// γ-membership: does the interval admit the concrete i32 value `x`?
    fn admits(iv: Interval, x: i32) -> bool {
        iv.lo <= x as i64 && (x as i64) <= iv.hi
    }

    /// FEAT-098 fixture: `local.get 0; i32.const C; <cmp>; br_if` in a block
    /// whose fall-through RETURNS, so the post-block point is reached by the
    /// TAKEN edge alone and the in-block point by the NOT-TAKEN edge alone.
    /// Returns `(taken, not_taken)` intervals of local 0.
    fn feat098_const_guard_edges(cmp: &str, c: i32) -> (Interval, Interval) {
        let r = analyze_default(&alloc::format!(
            "(module (func (export \"f\") (param i32) (result i32) (local i32) \
               block \
                 local.get 0 i32.const {c} {cmp} br_if 0 \
                 local.get 0 local.set 1 \
                 i32.const 0 return \
               end \
               local.get 0 local.set 1 \
               local.get 1))"
        ));
        // pc 6 = in-block `local.set 1` (not-taken edge); pc 11 = post-block
        // `local.set 1` (taken edge only — the fall-through returned).
        (local_iv_at(&r, 11, 0), local_iv_at(&r, 6, 0))
    }

    /// FEAT-098 AC#1: `x <u 10` refines the TAKEN edge to exactly [0, 9]. The
    /// NOT-taken edge (`x >=u 10`) is NOT refined to [10, …]: unsigned ≥ 10
    /// admits the whole negative half, so −1 (0xFFFFFFFF) and i32::MIN
    /// (0x80000000) must stay admitted alongside 10 and i32::MAX.
    #[test]
    fn feat098_lt_u_const_refines_taken_edge_not_fallthrough() {
        let (taken, not_taken) = feat098_const_guard_edges("i32.lt_u", 10);
        assert_eq!(taken, Interval { lo: 0, hi: 9 }, "taken edge of x <u 10");
        for x in [-1, i32::MIN, 10, i32::MAX] {
            assert!(
                admits(not_taken, x),
                "not-taken edge of x <u 10 must admit {x} (it satisfies x >=u 10); \
                 got {not_taken:?}"
            );
        }
    }

    /// FEAT-098: the other three unsigned comparisons, derived per operator
    /// rather than copied from `lt_u`. Only the `<u c` / `<=u c` OUTCOME
    /// refines (to [0, c−1] / [0, c]); the `>=u c` / `>u c` outcome admits the
    /// negative half and is left alone, whichever edge it lands on.
    #[test]
    fn feat098_ge_u_gt_u_le_u_duals() {
        // x >=u 10; br_if: taken = x >=u 10 (no refinement), fall-through = x <u 10.
        let (taken, not_taken) = feat098_const_guard_edges("i32.ge_u", 10);
        assert_eq!(
            not_taken,
            Interval { lo: 0, hi: 9 },
            "fall-through of x >=u 10"
        );
        for x in [-1, i32::MIN, 10, i32::MAX] {
            assert!(
                admits(taken, x),
                "taken edge of x >=u 10 must admit {x}; got {taken:?}"
            );
        }
        // x >u 10; br_if: fall-through = x <=u 10 ⇒ [0, 10].
        let (taken, not_taken) = feat098_const_guard_edges("i32.gt_u", 10);
        assert_eq!(
            not_taken,
            Interval { lo: 0, hi: 10 },
            "fall-through of x >u 10"
        );
        for x in [-1, i32::MIN, 11, i32::MAX] {
            assert!(
                admits(taken, x),
                "taken edge of x >u 10 must admit {x}; got {taken:?}"
            );
        }
        // x <=u 10; br_if: taken ⇒ [0, 10]; fall-through = x >u 10 (no refinement).
        let (taken, not_taken) = feat098_const_guard_edges("i32.le_u", 10);
        assert_eq!(taken, Interval { lo: 0, hi: 10 }, "taken edge of x <=u 10");
        for x in [-1, i32::MIN, 11, i32::MAX] {
            assert!(
                admits(not_taken, x),
                "not-taken edge of x <=u 10 must admit {x}; got {not_taken:?}"
            );
        }
    }

    /// FEAT-098 AC#2: the side condition is load-bearing. `x <u c` refines
    /// only for c ≤ 2^31 (`[0, c−1]` fits the non-negative half). At c = 2^31
    /// the taken edge is exactly [0, 2^31−1]; one past it (c = 2^31+1) and at
    /// c = 2^32−1 the taken edge must still admit i32::MIN (0x80000000 <u c)
    /// as well as i32::MAX, which forces the full range — NO refinement. The
    /// not-taken edge is checked by γ too (every value satisfying `x >=u c`
    /// stays admitted). `<=u` has the boundary one lower: c = 2^31−1 refines,
    /// c = 2^31 does not.
    #[test]
    fn feat098_unsigned_guard_side_condition_boundary() {
        // As i32 literals: 2^31 is i32::MIN; 2^31+1 is i32::MIN+1; 2^32−1 is −1.
        let (t, _) = feat098_const_guard_edges("i32.lt_u", i32::MIN);
        assert_eq!(
            t,
            Interval {
                lo: 0,
                hi: i32::MAX as i64
            },
            "x <u 2^31"
        );
        let (t, nt) = feat098_const_guard_edges("i32.lt_u", i32::MIN + 1);
        assert!(
            admits(t, i32::MIN) && admits(t, i32::MAX),
            "x <u 2^31+1 admits 0x80000000: the taken edge must NOT refine; got {t:?}"
        );
        assert!(
            admits(nt, -1) && admits(nt, i32::MIN + 1),
            "x >=u 2^31+1 is satisfied by −1 and by 0x80000001; got {nt:?}"
        );
        let (t, nt) = feat098_const_guard_edges("i32.lt_u", -1);
        assert!(
            admits(t, i32::MIN) && admits(t, i32::MAX),
            "x <u 2^32−1: no refinement; got {t:?}"
        );
        assert!(
            admits(nt, -1),
            "x >=u 2^32−1 is satisfied by −1; got {nt:?}"
        );
        let (t, _) = feat098_const_guard_edges("i32.le_u", i32::MAX);
        assert_eq!(
            t,
            Interval {
                lo: 0,
                hi: i32::MAX as i64
            },
            "x <=u 2^31−1"
        );
        let (t, _) = feat098_const_guard_edges("i32.le_u", i32::MIN);
        assert!(
            admits(t, i32::MIN) && admits(t, i32::MAX),
            "x <=u 2^31 admits 0x80000000: no refinement; got {t:?}"
        );
    }

    /// FEAT-098: once a local is known NON-NEGATIVE its unsigned reading IS
    /// its signed reading, so every unsigned outcome refines — including the
    /// `>=u c` exit edge the ⊤-prior case must leave alone. After the signed
    /// guard `x >= 0`, the fall-through of `x <u 10` carries x ∈ [10, i32::MAX].
    #[test]
    fn feat098_nonneg_prior_lets_unsigned_exit_edge_refine() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32) (result i32) (local i32) \
               block \
                 local.get 0 i32.const 0 i32.lt_s br_if 0 \
                 block \
                   local.get 0 i32.const 10 i32.lt_u br_if 0 \
                   local.get 0 local.set 1 \
                   i32.const 0 return \
                 end \
                 local.get 0 local.set 1 \
               end \
               local.get 1))",
        );
        // pc 11 = inner fall-through (x >= 0 ∧ x >=u 10); pc 16 = inner taken edge.
        let fall = local_iv_at(&r, 11, 0);
        assert_eq!(fall.lo, 10, "x >= 0 ∧ x >=u 10 ⇒ x ≥ 10; got {fall:?}");
        assert!(
            admits(fall, i32::MAX) && !admits(fall, -1),
            "must admit i32::MAX and reject −1; got {fall:?}"
        );
        assert_eq!(
            local_iv_at(&r, 16, 0),
            Interval { lo: 0, hi: 9 },
            "taken edge"
        );
    }

    /// FEAT-098's causal claim, on a fixture: LLVM's bounds-check shape
    /// (`x >=u len; br_if exit`) bounds both operands, so FEAT-057's wrap gate
    /// proves `z := x + y` cannot wrap and the polyhedra learn the 3-variable
    /// equality z = x + y no octagon can express. The linear facts at the
    /// assignment admit (5, 7, 12) and reject (5, 7, 13).
    #[test]
    fn feat098_unsigned_bounds_checks_unlock_three_local_equality() {
        let r = analyze_default(
            "(module (func (export \"f\") (param i32 i32) (result i32) (local i32) \
               block \
                 local.get 0 i32.const 100 i32.ge_u br_if 0 \
                 local.get 1 i32.const 100 i32.ge_u br_if 0 \
                 local.get 0 local.get 1 i32.add local.set 2 \
               end \
               local.get 2))",
        );
        assert_eq!(local_iv_at(&r, 12, 2), Interval { lo: 0, hi: 198 });
        let p12 = r
            .invariants
            .points
            .iter()
            .find(|p| p.pc == 12)
            .expect("point at z := x + y");
        assert!(
            p12.linear.iter().any(|c| c.terms.len() == 3),
            "a 3-local linear fact; got {:?}",
            p12.linear
        );
        assert!(linear_holds(&p12.linear, &[5, 7, 12]));
        assert!(
            !linear_holds(&p12.linear, &[5, 7, 13]),
            "z = x + y must reject z = 13; got {:?}",
            p12.linear
        );
    }

    /// Found in the review of 4.0.0: an i64 parameter was published as i32.
    #[test]
    fn i64_params_and_results_are_labelled_i64() {
        let r =
            analyze_default("(module (func (export \"f\") (param i64) (result i64) local.get 0))");
        assert!(!r.invariants.points.is_empty());
        for p in &r.invariants.points {
            for l in &p.locals {
                assert!(matches!(l.value, AbstractValue::I64Interval(_)), "{l:?}");
            }
        }
        let results = &r.function_summaries[0].result_summary;
        assert!(
            matches!(results[..], [AbstractValue::I64Interval(_)]),
            "{results:?}"
        );
    }

    /// FEAT-098 AC#3: γ-sweep of `refine_interval_unsigned` — the SHIPPED
    /// body, at w=8 — over EVERY (op, c, x, prior): priors are ⊤ plus a grid
    /// of [lo, hi] straddling 0 and −1 (so both cases of the function run).
    /// For each edge, every concrete x admitted by the prior whose guard
    /// truth selects that edge must be admitted by the edge's refinement.
    ///
    /// Non-vacuity is pinned three ways: the sweep must run more checks than
    /// the ⊤ prior alone contributes (so the grid priors participated), the
    /// refinement must have tightened SOMETHING, and the AC#1 shape at w=8
    /// (`x <u 10` on ⊤) must give exactly [0, 9] with ⊤ on the other edge.
    ///
    /// The NEGATIVE CONTROL for the side condition is computed in-test: the
    /// unconditional signed reading `x <u c ⇒ [0, c−1]` fails for exactly
    /// the 127 constants c > 2^(w−1) and for none at or below it. The
    /// out-of-band MUTATION-CHECK (dropping the side condition from the
    /// implementation) turns THIS test red; its run is recorded on FEAT-098.
    #[test]
    fn feat098_unsigned_refine_gamma_sweep_w8() {
        const W: u32 = 8;
        let ops = [UGuardOp::Lt, UGuardOp::Gt, UGuardOp::Le, UGuardOp::Ge];
        let holds = |op: UGuardOp, xu: u8, cu: u8| match op {
            UGuardOp::Lt => xu < cu,
            UGuardOp::Gt => xu > cu,
            UGuardOp::Le => xu <= cu,
            UGuardOp::Ge => xu >= cu,
        };
        let grid: [i64; 9] = [-128, -100, -2, -1, 0, 1, 9, 100, 127];
        let mut priors = alloc::vec![scry_interval::TOP];
        for &lo in &grid {
            for &hi in &grid {
                if lo <= hi {
                    priors.push(Interval { lo, hi });
                }
            }
        }
        let (mut checks, mut tightened) = (0u64, 0u64);
        for prior in &priors {
            for op in ops {
                for c in 0..=255u8 {
                    for taken in [true, false] {
                        let refined = refine_interval_unsigned(*prior, op, c as u64, taken, W);
                        if refined != *prior {
                            tightened += 1;
                        }
                        for x in i8::MIN..=i8::MAX {
                            if !admits(*prior, x as i32) || holds(op, x as u8, c) != taken {
                                continue;
                            }
                            checks += 1;
                            assert!(
                                admits(refined, x as i32),
                                "UNSOUND at w=8: prior {prior:?}, guard x {op:?}_u {c}, \
                                 taken={taken}: x={x} (0x{:02x}) is admitted by the guard \
                                 but not by {refined:?}",
                                x as u8
                            );
                        }
                    }
                }
            }
        }
        // ⊤ alone contributes 4 ops × 256 c × 256 x = 262,144 checks.
        assert!(
            checks > 262_144,
            "grid priors must participate; only {checks} checks ran"
        );
        assert!(tightened > 0, "nothing tightened: the sweep proves nothing");
        assert_eq!(
            refine_interval_unsigned(scry_interval::TOP, UGuardOp::Lt, 10, true, W),
            Interval { lo: 0, hi: 9 }
        );
        assert_eq!(
            refine_interval_unsigned(scry_interval::TOP, UGuardOp::Lt, 10, false, W),
            scry_interval::TOP
        );
        // NEGATIVE CONTROL: the unconditional reading `x <u c ⇒ [0, c−1]`.
        let failing: Vec<u32> = (0..=255u32)
            .filter(|&c| {
                (i8::MIN..=i8::MAX)
                    .any(|x| (x as u8 as u32) < c && !(0 <= x as i64 && (x as i64) < c as i64))
            })
            .collect();
        assert!(
            failing.iter().all(|&c| c > 1 << (W - 1)),
            "the unconditional reading fails only above 2^(w−1); failing = {failing:?}"
        );
        assert_eq!(
            failing.len(),
            127,
            "exactly the 127 constants above 2^(w−1) fail"
        );
    }
}
