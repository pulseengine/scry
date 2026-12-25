# scry — sound abstract interpretation for WebAssembly

**a verification pass built inside the [PulseEngine](https://pulseengine.eu)
toolchain.** scry over-approximates the reachable behaviour of fused Wasm
Core Model modules emitted by [meld](https://github.com/pulseengine/meld).
the same for whole components is planned.
it closes the third [DO-333](https://en.wikipedia.org/wiki/DO-333)
technique-class gap — sound static analysis — that PulseEngine's existing
deductive-proof and bounded-model-checking layers do not staff.

> scry is part of the [PulseEngine](https://pulseengine.eu) verification
> chain. it reads the modules meld fuses. two links are planned, not built:
> [loom](https://github.com/pulseengine/loom)'s optimizer using scry's
> invariants, and [sigil](https://github.com/pulseengine/sigil)-signed
> evidence per analysis run that
> [rivet](https://github.com/pulseengine/rivet) links back to requirements
> (REQ-005).

## tagline

*scry sees. loom acts.*

## what scry is

- **sound, not unsound**. scry over-approximates: it may flag behaviour
  that cannot happen, and it is built not to miss behaviour that can.
  released versions have had bugs that broke this; the
  [changelog](CHANGELOG.md) lists them. soundness is stated against the official [Wasm operational semantics](https://dl.acm.org/doi/10.1145/3062341.3062363)
  (PLDI 2017) and tracked toward mechanized proof against
  [WasmCert-Coq](https://github.com/WasmCert/WasmCert-Coq).
- **true for the wasm module, not for every build of it**. scry reads the
  module, not the machine code. `sound` on a call through a table means: the
  list of targets is complete as long as nothing outside WebAssembly's rules
  writes to the table. If a compiler puts the tables into memory the module
  can write, a store can change them, and the list no longer holds there.
- **the missing DO-333 leg**. PulseEngine already covers deductive proof
  ([Verus](https://verus-lang.github.io/verus/),
  [Rocq](https://rocq-prover.org/),
  [Lean](https://lean-lang.org/)) and bounded model checking
  ([Kani](https://model-checking.github.io/kani/), Z3 translation
  validation in loom). scry is the third class —
  abstract interpretation per the
  [Cousot framework](https://dl.acm.org/doi/10.1145/512950.512973)
  (POPL 1977) — explicitly named as the unstaffed layer in the
  [2026-04-22 overdo post](https://pulseengine.eu/blog/2026-04-22-overdoing-the-verification-chain/).
- **works on core modules**. scry's
  Core analysis runs on the fused module meld emits, so its invariants
  are about the code loom transforms. Analysis of whole components (handles,
  capabilities, host effects) before meld is planned and does not exist yet:
  scry rejects a component as input. from meld's `component-provenance`
  section scry repeats where each function came from, unchecked (DD-002).
- **reusable domain libraries**. the abstract domains (interval, bits,
  octagon, taint and others) are published as separate `scry-sai-*` crates.
  [synth](https://github.com/pulseengine/synth) uses the analyzer crate,
  `scry-sai-core`, in its tests.
- **made for safety standards**. what scry writes can support work under
  DO-178C/DO-333, ISO 26262-6, IEC 61508-3, IEC 62304, EN 50128 and
  ECSS-Q-ST-80C. no authority has assessed it.

## status

<!-- claim id=version: "scry-sai-core" crates.io max_version == workspace version -->
<!-- claim id=crates: publish.rs lists 13 scry-sai-* crates -->
<!-- claim id=admit-free: 0 Admitted/admit/Axiom across proofs/rocq/*.v -->
**v4.0.0 shipped** — scry is a working abstract interpreter, not a scaffold. Shipped and on crates.io: **13 pure
`scry-sai-*` crates** (interval, octagon, pentagon, known-bits/congruence, IEEE-754
float, Component-Model handle-state, linear-memory segmentation, convex
polyhedra, taint, provenance, the analyzer core, the viz, and the `scry-mcp`
MCP server) driving
`analyze()` over parsed Wasm; a host
wasmtime harness; runtime-trap classification (PROVEN-SAFE vs POTENTIAL-TRAP);
ranked remediation guidance + a structured `guidance.json`; and a GitHub Pages
[verification dashboard](https://pulseengine.github.io/scry).

Soundness evidence is **scoped, not flattened** (mirrors the dashboard's Scope &
limitations block):

- **Mechanized (Rocq, admit-free):** 20 `.v` proofs, **0 `Admitted` / `admit` /
  `Axiom`** — the domain lattices + core transfers, incl. `i32.add` vs the
  OFFICIAL two's-complement wrapping semantics (`WrapAdd.v`). The proofs are
  about models of the algorithms, written by hand, not about the Rust code.
- **γ-sweep-validated (tested, NOT mechanized):** the harder transfer
  algorithms — float round-to-nearest, known-bits at w=32/64 (issue #105), and
  the polyhedra Fourier–Motzkin entailment.

Releases are cosign-signed with CycloneDX SBOMs and SHA256SUMS. SLSA v1
provenance covers the component, not the native programs. The plans are in
[docs/release-plan-next.md](docs/release-plan-next.md).

## is this for you?

scry is **for** you if any of these match:

- you ship safety-critical Wasm components through the PulseEngine
  pipeline and want static analysis of the DO-333 kind alongside
  Kani BMC and Verus proofs.
- you're hitting Wasm static-analysis tools whose call graphs are
  empirically unsound on `call_indirect` (83% of real Wasm — per
  [Lehmann et al. ISSTA 2023](https://2023.issta.org/details/issta-2023-papers/16/That-s-a-Tough-Call-A-Study-of-the-Challenges-of-Call-Graph-Construction-for-Wasm))
  and need an analysis whose soundness story is named.
- you want invariants in a published JSON format that an optimizer can
  read. (loom does not read them yet.)

scry is **probably not** for you if you want:

- an analysis of whole components. scry reads core modules only.
- a vulnerability scanner with low setup overhead — use
  [Wasmati](https://github.com/wasmati/wasmati) (Code Property Graph)
  for fast pattern-matching on Wasm binaries.
- a dynamic Wasm analyzer — use
  [Wasabi](http://wasabi.software-lab.org/) (binary instrumentation)
  or [Wastrumentation](https://github.com/wastrumentation/wastrumentation)
  (source-level, ECOOP 2025) for execution-trace-based analysis.
- a Rust-only deductive verifier — use
  [Verus](https://verus-lang.github.io/verus/) or
  [Kani](https://model-checking.github.io/kani/) directly; scry's
  level is Wasm, not Rust MIR.
- the industrial commercial AI for C/Ada — use
  [Astrée](https://www.absint.com/astree/index.htm); scry doesn't
  target C/Ada and won't.

## quickstart

```sh
cargo install scry-sai-viz
scry-viz module.wasm          # writes module.html and module.guidance.json
scry-viz check module.wasm    # one line for CI; fails on a malformed result
```

`module.html` shows the functions, calls, value ranges and trap verdicts.
`module.guidance.json` holds the verdicts for tools and agents. to use scry from
Rust, add `scry-sai-core = "4"`.

scry has no limit on its own run time. run it with a time limit on modules you
do not know.

## standards scry can support

| standard | technique class |
|---|---|
| DO-178C + DO-333 | abstract interpretation (DO-333 §FM.4.4) |
| ISO 26262 | static analysis (26262-6 §9) |
| IEC 61508 | static analysis (61508-3 Annex B) |
| IEC 62304, EN 50128, ECSS-Q-ST-80C | static analysis |

scry has not been qualified under any of them. what its evidence covers, and what
not, is in [docs/qualification-dossier-v1.md](docs/qualification-dossier-v1.md).

## architecture — where scry sits

```
   ┌─────────────────────────────────────────────────────────┐
   │  Component Model layer (WIT-typed components)           │
   │  ┌─ scry pre-meld (planned) ───────────────────────┐    │
   │  │  resource-lifetime · capability-flow · effects  │    │
   │  └─────────────────────────────────────────────────┘    │
   └─────────────────────────────────────────────────────────┘
                            ▼ meld static fusion
   ┌─────────────────────────────────────────────────────────┐
   │  Core Wasm layer (fused module)                         │
   │  ┌─ scry post-meld (v0.1 baseline) ────────────────┐    │
   │  │  interval · region-memory · reachability ·      │    │
   │  │  sound call-graph · compositional summaries ·   │    │
   │  │  taint                                          │    │
   │  └──────────┬──────────────────────────────────────┘    │
   │             ▼ invariants (JSON; signing is planned)     │
   │  ┌─ loom optimizer ────────────────────────────────┐    │
   │  │  bounds-check elision · constant fold · DCE     │    │
   │  │  + Z3 translation validation per pass           │    │
   │  └─────────────────────────────────────────────────┘    │
   └─────────────────────────────────────────────────────────┘
                            ▼ optimized fused Wasm
   ┌─────────────────────────────────────────────────────────┐
   │  Downstream consumers                                   │
   │   • witness   ── MC/DC on the same module               │
   │   • synth     ── AOT to ARM/RISC-V (invariants help)    │
   │   • kiln      ── runtime executes the optimized Wasm    │
   │   • sigil     ── signs the evidence bundle (planned)    │
   │   • rivet     ── links scry attestations to requirements│
   └─────────────────────────────────────────────────────────┘
```

shared cross-layer flows:

- meld can write a `component-provenance` section that maps the functions of the
  fused module back to their component and function. scry shows it.
- planned: scry analyses the original components before meld and uses this
  mapping to place the results in the fused module (DD-002).
- planned: witness uses scry's reachability to predict coverage gaps (an
  over-approximation of unreachable branches narrows the witness MC/DC
  coverage frontier).
- planned: sigil signs the invariant JSON; rivet links the signed digest as
  `verified-by` evidence on the originating requirement.

## design decisions worth reading first

| decision | what's open | where |
|---|---|---|
| DD-001 | pipeline placement: post-meld between meld and loom | `artifacts/design.yaml#DD-001` |
| DD-002 | Component-Model AI placement: decided 2026-05-26, planned: scry analyzes original component sources. exists: meld's `component-provenance` custom section | `artifacts/design.yaml#DD-002` |
| DD-003 | soundness substrate: WasmCert-Coq + Iris-Wasm | `artifacts/design.yaml#DD-003` |
| DD-004 | reusable wasm-lattice crate decoupled from Wasm front-end | `artifacts/design.yaml#DD-004` |
| DD-005 | v0 domain set: interval + region-memory + reachability + sound call-graph | `artifacts/design.yaml#DD-005` |
| DD-006 | compositional summary-based interprocedural AI | `artifacts/design.yaml#DD-006` |
| DD-007 | sigil-signed in-toto attestations linked from rivet | `artifacts/design.yaml#DD-007` |

## prior art — what we read, what we build on

every cited paper is a `academic-reference` rivet artifact in
`artifacts/research.yaml`. the most load-bearing:

- **[Cousot & Cousot, POPL 1977](https://dl.acm.org/doi/10.1145/512950.512973)**
  — the framework. every soundness theorem reduces to this.
  `AC-001`.
- **[Haas, Rossberg, Schuff et al., PLDI 2017](https://dl.acm.org/doi/10.1145/3062341.3062363)**
  — the official Wasm operational semantics. the concrete semantics
  scry over-approximates. `AC-002`.
- **[Watt, Rao et al., FM 2021](https://hal.science/hal-03353748)**
  — WasmCert-Coq and WasmCert-Isabelle, the mechanized semantics.
  the substrate scry's soundness proofs target. `AC-003`.
- **[Rao, Georges et al., PLDI 2023](https://dl.acm.org/doi/10.1145/3591265)**
  — Iris-Wasm. higher-order separation logic on top of WasmCert-Coq;
  the natural frame for modular/relational scry proofs. `AC-004`.
- **[Brandl, Erdweg, Keidel, Hansen, ECOOP 2023](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ECOOP.2023.5)**
  — modular abstract definitional interpreters for Wasm. proves AI
  for Wasm Core is practical (full Wasm 1.0 in ~1600 LOC). the
  pattern wasm-lattice imitates. `AC-006`.
- **[Scherer, Blaabjerg, Sjösten, Maffei, CCS 2025](https://arxiv.org/abs/2509.08758)**
  — Wanilla. first sound noninterference AI for Wasm; the v0.8 taint
  baseline. `AC-007`.
- **[Paccamiccio, Raimondi, Loreti, 2024](https://arxiv.org/abs/2407.14527)**
  — sound `call_indirect` resolution via value-domain AI; the v0.3
  call-graph technique. `AC-008`.
- **[Menon & Wagner, WAW 2025 at POPL](https://popl25.sigplan.org/details/waw-2025-papers/4/The-WebAssembly-Component-Model)**
  — the spec authors' opening of Component Model formalization; the
  named gap scry's v0.7+ phase 2 attacks. `AC-009`.

## further reading

- **[`docs/intro-to-abstract-interpretation.md`](docs/intro-to-abstract-interpretation.md)**
  — friendly explainer of abstract interpretation and "soundness"
  for readers who've never met the term. Builds intuition with a
  worked `safe_index` example, explains the lattice/widening trick,
  and connects to what scry actually does on Wasm. ~10 minutes to
  read, no math required.
- **[`docs/architecture.md`](docs/architecture.md)** — how scry v0.1
  fits together end-to-end: the two-component WIT split, the 8-layer
  Bazel build pipeline, the WAC composition contract, the runtime
  cross-component probe, and where each stage of the PulseEngine
  verification loop sits today. With mermaid diagrams.
- **[`docs/roadmap.md`](docs/roadmap.md)** — per-version plan with
  research links and the composition narrative (witness-style).
  Verus + Rocq proof toolchain wires in at v0.2 (see `FEAT-012`).
- **[`CHANGELOG.md`](CHANGELOG.md)** — Keep-a-Changelog format,
  read by `release.yml` to populate GitHub Release notes.

## where to look in this tree

- `crates/` — the analyzer (`scry-analyze-core`), its domains, `scry-viz`, `scry-mcp`
- `proofs/` — the Rocq and Verus models and their ledger
- `contracts/` — JSON schemas for other tools
- `artifacts/` — requirements, features, design decisions and their tests
- `docs/` — guides and the dossier

## related projects

- **[rivet](https://github.com/pulseengine/rivet)** — typed artifact
  graph + V-model traceability. scry artifacts live here.
- **[meld](https://github.com/pulseengine/meld)** — static WASM
  component fusion. scry analyses the module it writes. planned: a scry pass
  on the components before meld.
- **[loom](https://github.com/pulseengine/loom)** — verified WASM
  optimizer. planned: scry invariants strengthen its transformation
  preconditions (bounds-check elision, constant fold, DCE).
- **[witness](https://github.com/pulseengine/witness)** — MC/DC
  branch coverage for WASM. planned: scry's reachability for
  coverage-gap prediction.
- **[synth](https://github.com/pulseengine/synth)** — WASM-to-ARM
  AOT transcoder. uses `scry-sai-core` in its tests.
- **[kiln](https://github.com/pulseengine/kiln)** — Wasm runtime for
  safety-critical systems. executes the scry-vetted, loom-optimized
  output.
- **[sigil](https://github.com/pulseengine/sigil)** — supply-chain
  signing. planned: in-toto envelopes around scry's evidence.
- **[spar](https://github.com/pulseengine/spar)** — AADL v2.3
  toolchain. scry results allocate back to AADL components for
  architecture-level traceability.

## why this exists

PulseEngine's stack already has the deductive-proof leg (Verus, Rocq,
Lean) and the bounded-model-checking leg (Kani, Z3 in loom). DO-333,
ISO 26262-6 §9, IEC 61508-3 Annex B, and the rest of the credit-bearing
standards recognize a third leg: **abstract interpretation**. the
PulseEngine 2026-04-22 blog post named this gap. scry closes it.

separately: there is no publicly available sound abstract interpreter
for the WebAssembly Component Model as of 2026. the spec authors
themselves opened the formalization question at WAW 2025; the
literature on Core-Wasm AI is young (post-2020) and growing. scry's
phase-2 component pass is a real novel-contribution opportunity, not
a re-implementation of existing work.

---

## status of this README

the plans in the design and roadmap files describe what scry is meant to become;
the status section above says what exists. `artifacts/` holds the status of each
feature.

`rivet list --type feature --format json` returns the machine-readable
roadmap. `rivet coverage` returns the evidence-to-requirement
coverage. `rivet impact --since HEAD~1` shows which scry artifacts a
given commit changes.
