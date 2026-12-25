---
id: DOC-QUAL-DOSSIER-V1
type: spec
status: draft
title: scry tool-qualification dossier (DO-330 TQL-5 / ISO 26262-8 §11)
tags: [dossier, qualification, do-330, iso-26262, tql-5, tcl, capstone, v3.0]
references: [FEAT-050, G-005, FEAT-040, FEAT-045, FEAT-046, FEAT-048, REQ-002, MF-006, CA-011]
---

# scry tool-qualification dossier (v1, DO-330 TQL-5 / ISO 26262-8 §11)

The G-005 capstone ([[FEAT-050]], [[CA-011]]). This dossier assembles the
assessor-facing qualification package for **scry** as a *verification* tool
(a tool that can fail to detect an error in the item, but cannot itself insert
one) and maps every objective of the two target qualification frameworks —
**DO-330 Tool Qualification Level 5 (TQL-5)** and **ISO 26262-8:2018 §11 Tool
Confidence Level (TCL)** — to a concrete scry artifact: a mechanized proof, a
runnable test, a CI gate, or an explicit scope/limitation statement.

> **Read this first.** This is a draft. scry has not been qualified, and no
> authority has assessed it. The proofs are about hand-written models of the
> algorithms, not about the Rust code that ships; tests are the only link between
> the two. Released versions gave wrong PROVEN-SAFE verdicts (see `CHANGELOG.md`).
> Every "mechanized" claim below
> names an admit-free, axiom-free Rocq or Verus file that `bazel test`
> re-checks in CI. Evidence that is *test-* or *γ-sweep-validated but not
> machine-proven* is labelled as such and never presented as mechanized. The
> scope/limitation statement (§5) enumerates exactly what scry does NOT soundly
> analyze. This dossier deliberately under-claims: see the "not yet mechanized"
> column and the honesty notes in §6.

## 1. Tool operational requirements (draft)

scry is a **static analyzer for Core WebAssembly**. Its
outputs, each meant to over-approximate the concrete semantics except where the
table says otherwise, are:

| Output | Meaning | Feature |
|---|---|---|
| Interval / region invariants | per-program-point value ranges & memory regions | FEAT-005/007 |
| Octagon relational constraints | `x − y ≤ c`, `x + y ≤ c` between locals | FEAT-016/041 |
| Known-bits / congruence facts | alignment / stride of locals | FEAT-037 |
| Pentagon guards | `index < length` strict relations | FEAT-044 |
| Reachable-from-exports set | meant to be a superset of live functions | FEAT-022/039 |
| **Gap report** | places where the interpreter gave up; one entry can stand for a whole skipped region | FEAT-040 |
| **Trap verdicts** | div-by-zero / signed-overflow / OOB-memory: PROVEN-SAFE vs POTENTIAL-TRAP | FEAT-045/046 |
| **Float intervals** | f32/f64 ranges incl. NaN/±∞; the sign of zero is not tracked | FEAT-047 |
| **Handle-lifetime faults** | possible use after drop / double drop; an empty list proves nothing | FEAT-049 |

**Tool operational requirement (soundness).** For every output except the handle
findings, the reported abstract value shall over-approximate every concrete
execution, and PROVEN-SAFE shall be given only when the trap can't happen on any
run. This is the requirement, not a proven fact about the Rust code. scry gives
no stack sizes and no "no fault" verdict.

## 2. What scry offers beyond tests

The argument (see [[CA-011]]) rests on three kinds of evidence instead of tests
alone: hand-written **models** of the core algorithms are proven in Rocq, MC/DC
is measured on a Wasm build of the analyzer (what it covers is in the note in
§3), and CI compares the verdicts with real runs. Whether an assessor credits
this is open.

## 3. DO-330 TQL-5 objective → artifact map

TQL-5 (the level for a verification tool that cannot insert an error) requires,
per DO-330 Table T-0/T-1 (tool operational requirements & verification):

| DO-330 objective | scry artifact | Kind |
|---|---|---|
| T-0(1) Tool Operational Requirements defined | §1 above; `artifacts/` rivet REQ-001..017 | scope |
| T-0(2) TOR correct & complete | `rivet validate` (CI gate); `rivet coverage` traceability report (assessor-run, §8) | gate |
| T-1(1) Tool operational use verified vs TOR | `crates/scry-host-tests` (host runs the composed `scry.wasm`) + `SCRY_COMPONENT_PATH` release-wasm oracle | test |
| T-1(3) Robustness of tool operation | γ-sweep tests (interval/octagon/bits/pentagon/float/handle), adversarial clean-room per soundness feature — see the scope note below for which of these CI executes | test |
| T-1(4) TOR verification complete | `bazel test //proofs/rocq/... //proofs/verus/...` + per-package `cargo test` (enumerated in `ci.yml`, claim-gated) + MC/DC gate — see the scope note below | gate |
| Soundness of the analysis (credit basis) | admit-free Rocq proofs of hand-written models (§4), Verus join proof, comparison with real runs, MC/DC truth tables | proof of models + test |
| Configuration management | git + version-pinned deps (`Cargo.lock`, Bazel `MODULE.bazel`); release artifacts **cosign-signed (sigstore keyless OIDC)**; SLSA-v1 build provenance for the component only (`release.yml`) | gate |
| Tool operational environment defined | `MODULE.bazel` (Bazel+Nix pins: Rocq 9.0) and `Cargo.toml` (wasmparser 0.263), `rust-toolchain` | scope |

> **Scope note on the CI-gate citations (corrected 2026-08-26, scry#141).**
> Two of the rows above previously cited evidence materially broader than what
> CI executed, and an assessor would have read them as stronger than they were.
>
> * **`bazel test //...` was never run by CI.** The only Bazel test invocations
>   are `//proofs/rocq/...` and `//proofs/verus/...`. The crate-level target
>   `rust_test(scry_analyze_core_test)` exists in `crates/scry-analyze-core/BUILD.bazel`
>   but no workflow invokes it. The row now names the targets that actually run.
> * **`cargo test` was per-package, not workspace-wide.** At the time this
>   dossier was written CI ran four packages — `scry-host-tests`,
>   `scry-sai-provenance`, `scry-sai-taint`, `scry-sai-octagon` — which is **51
>   of 273 workspace tests**. The analyzer core (`scry-sai-core`, 106 tests) was
>   not among them. Of the six γ-swept domains cited under T-1(3), only
>   **octagon** was executed by CI; the other five ran locally only.
> * **The MC/DC gate measures a population that is largely not scry's code.**
>   In the sampled report, **zero of twelve** full-MC/DC decisions were in
>   first-party source — the rest were Rust core/alloc, `wasmparser` and
>   `dlmalloc` (scry#117). The gate is real; what it is a gate *on* is narrower
>   than "scry's decisions".
>
> The package list is now enumerated in `ci.yml`. `tools/check-gate-coverage.py`
> fails the build when a publishable crate is missing from it. Nothing checks
> this note against the CI scope, except the two `bazel test` targets
> (`claims.yaml`).

## 4. Mechanized-soundness inventory

Every row is about a hand-written model, not about the Rust code.

0 `Admitted`/`Axiom`/`admit.` by text search, and a kernel `Print Assumptions`
audit in the `Rocq Formal Proofs` job (FEAT-105). Rocq: re-checked by `bazel test //proofs/rocq:...` in
the required `Rocq Formal Proofs` CI job on every pull request and push to main
(FEAT-105). Verus: `//proofs/verus:...` runs only when proof files or
`MODULE.bazel` change and is informational (`continue-on-error: true`, #207):

| Proof file | Property | Feature |
|---|---|---|
| `Soundness.v` | interval γ-soundness: ⊥/const/⊑/join/meet/**add** over ℤ | FEAT-010 |
| `Lattice.v` | interval order reflexive+transitive | FEAT-012 |
| `Region.v` | region-memory domain γ-soundness | FEAT-011 |
| `CallGraph.v`, `Reachability.v`, `Reachable.v` | call-graph + reachable-from-exports superset soundness | FEAT-011/022 |
| `WriteSetHavoc.v`, `LoopFixpoint.v`, `GuardRefine.v` | loop/branch abstraction soundness | FEAT-016 |
| `OctagonProject.v`, `OctagonStrongClose.v` | octagon→interval rounding + Miné strong-closure soundness | FEAT-016 |
| `StackBound.v` | model of a stack bound; scry reports no stack sizes in this version | FEAT-021 |
| `BitsCongruence.v` | congruence over wrapping ints | FEAT-037 |
| `Pentagon.v` | pentagon join/order/close soundness | FEAT-044 |
| `Float.v` | float-interval **lattice** soundness (join/order/meet) | FEAT-047 |
| **`WrapAdd.v`** | **`i32.add` sound vs the OFFICIAL two's-complement wrapping semantics, incl. the wrap case** | FEAT-048 |
| `Segment.v` | linear-memory segments: join, order, strong and weak store, load | FEAT-058 |
| `Poly.v` | polyhedra **lattice** laws only (entailment and hull are tested, not proved) | FEAT-057 |
| `ObligationId.v` | when an obligation's identity survives an edit, with a counterexample | FEAT-064 |
| `Handle.v` | affine handle-state lattice + drop/use transition soundness | FEAT-049 |
| `proofs/verus/join_proofs.rs` | interval join commutative + bottom-identity **up to γ** (semantic) | FEAT-012 |

**Executable evidence** (runnable, version-pinned; not deductive proof):

- **MC/DC** — `witness` reconstructs the truth tables of the decisions in
  `scry_mcdc.wasm`, a build of the analyzer made for this measurement; the `mcdc` CI job is a live gate
  (floor tracked). The transfer functions carry `#[inline(never)]` so each stays
  an MC/DC-visible DWARF cluster (DD-012).
- **γ-sweeps** — each pure domain crate brute-forces its lattice laws + transfer
  soundness against a concrete-semantics oracle over a value grid (the float
  sweep spans f32+f64 incl. ±0/subnormals/±∞/NaN; the interval/octagon/bits
  sweeps span the small-width grid).
- **Differential test** — generated modules run under wasmtime, and the run is
  compared with the trap verdicts, the call graph and the reachable functions
  (`crates/scry-host-tests/tests/differential.rs`).

## 5. Scope / limitation statement (fed by the FEAT-040 gap report)

The machine-readable [[FEAT-040]] gap report (`AnalysisResult.gaps`) enumerates,
per analyzed module, the places where the interpreter gave up: unsupported ops,
`br_table`, non-i32 memory addresses, and havocked control-flow regions. After
scry gives up on a function or skips a region, there is one entry for it and none
for the operators behind or inside it. The **general** limitations qualification must account for:

- **Interval interpreter** degrades to ⊤ (and the gap report records it) on:
  unsupported operators, `drop`/`select`/`nop` (not modelled in the interval
  transfer), `br_table`, and non-i32-shaped memory addresses.
- **Trap detection** (FEAT-045/046) is loop-conservative: a divisor/address
  widened by the loop fixpoint yields POTENTIAL-TRAP even when a tighter analysis
  could prove safety (sound; imprecise). Narrow/float memory widths and
  imported/growable memory ⇒ POTENTIAL-TRAP.
- **Float domain** (FEAT-047) is surfaced by a straight-line pass
  (`compute_float_facts`), sound but stopping at the first control-flow op; its
  rounding transfers are **γ-sweep-validated, not Rocq-mechanized** (only the
  lattice is mechanized — see §6).
- **Handle-state** (FEAT-049) detects use-after-drop / double-drop on
  single-basic-block straight-line paths via the canonical-ABI `[resource-drop]`
  / `[method]` call convention; handles round-tripped through globals/linear
  memory, or across control flow, are conservatively not flagged (no false
  report; real bugs on those paths are missed — a completeness gap, not a
  soundness one).
- **Stack sizes** are always `unknown` in this version, with a reason.

## 6. Honesty notes (deltas from an aspirational reading)

Recorded so the dossier never over-credits:

1. **REQ-002 ("proven vs the OFFICIAL Wasm semantics")** — now true
   for a model of `i32.add`: `WrapAdd.v` (FEAT-048) proves a hand-written model of
   the transfer sound against two's-complement wraparound mod 2³² (the semantics the
   spec mandates and WasmCert-Coq mechanizes). It is modelled directly; scry does
   **not** yet import the WasmCert-Coq development, and the other integer/float
   transfers are **not** yet proven against the official semantics (γ-sweep /
   `Soundness.v`-over-ℤ only). Do not read REQ-002 as discharged tool-wide.
2. **Float rounding** — `Float.v` mechanizes the *lattice*; the round-to-nearest
   arithmetic transfers are γ-sweep-validated only (Flocq mechanization is named
   future work, as with the octagon DBM and known-bits value transfers).
3. **The Verus join proof** was, at one point, a false structural-equality claim
   masked by a broken toolchain; it is now the true **semantic (γ) equality**
   statement and the Verus CI job verifies it. The history is recorded, not
   hidden.
4. **MC/DC** credits decision coverage of that measurement build, not a soundness
   proof; it is complementary evidence, not a substitute for §4.

## 7. ISO 26262-8:2018 §11 — Tool Confidence Level

Per §11.4.5, TCL is derived from Tool Impact (TI) × Tool error Detection (TD):

- **TI2** — a scry error (a missed unsoundness → a wrongly-credited property)
  *could* lead to a violation of a safety requirement of the item ⇒ TI2.
- **TD: not claimed.** Earlier versions of this dossier derived TD1, and with it
  TCL1 (no further tool qualification). That conclusion is **withdrawn**: the
  proofs are about models, and wrong PROVEN-SAFE verdicts reached releases
  without being detected (v3.4.0 and before, see `CHANGELOG.md`).
- A user who relies on scry has to determine TD and TCL for their own use.

| ISO 26262-8 §11 objective | scry artifact | Kind |
|---|---|---|
| §11.4.4.2 Tool use case / TI | §1, §7 | scope |
| §11.4.5 TD argument | none claimed; input for it in §2, §4 and the MC/DC job | — |
| §11.4.6 Qualification (if > TCL1) | not done | — |
| §11.4.8 Increased confidence from use | version-pinned CI history; per-feature clean-room verdicts | gate |

## 8. Assessor entry points

- Soundness proofs: `proofs/rocq/*.v`, `proofs/verus/*.rs` — `bazel test
  //proofs/rocq/... //proofs/verus/...`.
- Coverage: the `mcdc` CI job (witness truth tables).
- Scope per artifact: `scry-viz <module>` writes the gaps into the page; from
  Rust, `analyze()` returns them in `AnalysisResult.gaps`.
- Traceability: `rivet coverage` over `artifacts/` (STK→SYS→SR + dev
  REQ/FEAT/DD, and the parallel ASPICE V-model spine, FEAT-033).
- Known mistakes per version: `CHANGELOG.md`.
