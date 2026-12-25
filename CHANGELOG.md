# Changelog

All notable changes to scry are documented here.

Format: [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).
Versioning: [SemVer 2.0](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [4.0.0] — 2026-12-23

### Added

- **Schema `scry/safe-accesses/v2`** (`contracts/scry-safe-accesses-v2.schema.json`,
  #114). It fixes `pc` as the index among all operators in the body, `nop`
  included. scry does not write this file yet (FEAT-069); loom is the producer
  and synth the reader. `artifacts/seams.yaml` records the agreement.

- **proof-audit runs as a WASI component in CI** (FEAT-105). The Rocq job
  builds `tools/proof-audit` for `wasm32-wasip2`, runs its 23 unit tests under
  wasmtime 51.0.2, and requires the component to match the native binary
  (stdout and exit code) on the real audit, the ledger, the planted-Axiom
  control, two usage errors and the generated audit file. A smaller comparison,
  without the real audit and the planted Axiom, runs under kiln 0.9.1 (covalent layer 2026.12.5) on the `meld fuse
  --reproducible` output, in the
  separate advisory workflow `component-kiln.yml`.

### Changed

- **scry no longer reports stack sizes** (FEAT-021). The sizes in v1.10.0 to
  v3.4.0 could be too small, and so could those of two repaired versions that
  were never released. Every figure in `stack-usage` is now `unknown`, and the
  new field `reason` says why. `unknown` says nothing about how much stack a
  module needs. **Stack sizes from 1.10.0 to 3.4.0 can be too small; measure
  again whatever was chosen from them.** The field `sp-global` is gone, because an empty value read as
  "no stack", and so is the advisory `unbounded-stack`. Code built against the
  old WIT record must be regenerated.
- **What scry does not know, it no longer calls safe.** A module that uses a
  second, shared, 64-bit or custom-page memory, GC types, or an operator
  outside MVP, sign extension, saturating conversion, bulk memory and tail
  calls gets no `ProvenSafe` verdict, and a gap names the reason.

- **The component returns the trap verdicts** as `trap-checks`. Until now a
  component user saw only messages, and those could call an access safe that
  traps. Code built against the old WIT record must be regenerated.

- **`InvalidModule` is now `UnreadableModule`** (`unreadable-module` in the
  component). scry also returned it for valid modules that use a proposal the build
  can't read.
- **Texts say what scry knows and no more.** The page and the feed state that the
  Rocq proofs are about models of the algorithms, not about the Rust code, and no
  longer promise that every verdict holds on all runs.

- **The feed `guidance.json` has format 8** (`guidance_schema`). The class
  `definite-fault` and the code `unbounded-stack` are gone, and
  `use-after-drop` and `double-drop` have new names (below). `scry-mcp` answers a
  query for the old class with an error. `AdvisoryClass::rank()` now returns 0,
  1, 2 for the remaining classes, before it was 1, 2, 3.
- **`trap_checks` has an entry for every division, remainder, load and store**,
  also in code that scry skips or that never runs, so there are more entries than
  before. A gap's `op` can be a phrase such as `a second memory`.
- **Don't compare obligation ids of two builds.** The documentation called them
  stable. After an operator of the same kind is inserted, the same id can name
  another operation, so a division that still traps can look fixed. The ids have
  not changed, only what scry says about them.
- **What scry takes over from meld's provenance section** is now worded as the
  section's claim. scry compares neither the hash nor the origins.
- **The WIT package is still called `pulseengine:scry@0.1.0`** although its
  records and errors changed. The name does not tell the versions apart.

### Removed

- **The comparison of two builds** (FEAT-065, FEAT-072, #122): `scry-viz delta`
  with its page, `delta.json` and `verify.json`. In the libraries,
  `verify_against` with its types, and in `scry-sai-viz` `compute_delta`,
  `render_delta_html`, `render_delta_json`, `render_verify_json`, `Delta`,
  `DeltaRow` and `AliasStatus`. The command now ends with exit code 2 and says why. It
  could say PASS although a function now traps, when another function with the
  same name stopped trapping in the same edit, and FAIL after one instruction
  that does nothing. Nothing replaces it yet. v3.3.0 and v3.4.0 have this
  mistake. The public dashboard no longer shows changes between releases.
- No Windows builds from this version on; v3.4.0 is the last one.
- **Messages that said more than the verdict.** "bounds-check elision safe" came
  from an early pass over a loop and could stand next to an access that traps.
  "call_indirect resolved to N target(s)" could name fewer targets than run. Read
  `trap-checks` and `call-graph` instead. Other messages now appear once, not
  once per pass.
- **`verified-premises`.** It called a module closed although its exports can be
  called from outside, and an exported memory bounded although others can grow
  it. The claims in `provenance` are meld's. scry checks only that a module
  claimed to have bounded memory has no `memory.grow`.
- **The advisory class `DefiniteFault`.** Its answer was wrong: scry called a
  handle used after a drop a certain fault, also in code that never runs and for
  a number the host had given to a new handle. scry still finds the same places
  and now reports them as `UnprovenObligation`
  with the codes `possible-use-after-drop` and `possible-double-drop`.
- **`wrap_gate_sites` in the library**, with `WrapGateSite`, `WrapGateShape` and
  `WrapGateOutcome` (FEAT-098). It could say `Proven`, "this addition cannot
  wrap", for one that does: the answer of an early pass over a loop stayed after
  scry gave up on that loop. v3.4.0 has this mistake. The field was only
  reported; no verdict was computed from it.
- **`kind` of a taint finding** ("explicit" or "implicit"), its type
  `TaintFindingKind`, and the words
  "violation" and "leaks". A finding means that scry cannot rule out a dependence
  on a secret. The JSON schema still accepts `kind` in older documents.

### Fixed

- **`widening-threshold` now has an effect** (#213). It was checked and then
  ignored. Values above 16 are refused as `invalid-config`; the default stays 3.
- **A malformed `component-provenance` section is always reported** (#216), not
  only when the caller asks for diagnostics.
- **README, dossier and contract texts say what exists** (#214, #220): loom does
  not read scry's invariants yet, and sigil does not sign analysis runs. The
  README's examples used programs that never existed. The dossier no longer
  claims TCL1, and no longer that the shipped Rust code is proven.
- **Relations between floats.** scry reported `a - b <= 0` for a float and its
  copy, which is false for NaN.
- **An i64 value for an i32 result** after a `call_indirect` whose table entry
  has another signature.
- **The page showed an export named `f` as C++ `float`.**
- **Every call with an incomplete list of targets now says why** when
  diagnostics are on: scry follows only table 0, the table is imported or
  exported, the module writes to it, or its entries are not all known or it may grow. Before,
  a marked call in code that scry skips had no message. `sound` on a call is
  about the WebAssembly module: a compiler that puts the tables into memory the
  module can write breaks it.
- **Gaps were counted once per pass over a loop.** One place is now one gap.
- **i64 and float locals were shown as i32** after scry gave up on them, and
  i64 parameters always, and results taken from them.
- **`scry-mcp query` ignored a filter value it could not read** and returned
  every match. It is now an error. An unknown filter name is still ignored.
- **False `ProvenSafe` verdicts** (#284). scry could call a division safe that
  traps, because it read a stale operand after a call to an import or after an
  uninterpreted `if` or typed `block`, dropped branches out of such a region,
  and ignored early returns when computing a function's result. v3.4.0 does
  this on all 15 test modules. Program points, function results and call-site
  arguments were affected the same way. Some facts are now weaker.
- **False `ProvenSafe` verdicts on memory accesses and more divisions.** A
  static offset above 2 GiB was read as negative, a negative address as below
  zero, and an access to a second memory was checked against the first one's
  size. Custom page sizes and table initialisers were ignored, and a verdict
  from an early pass over a loop survived when a later pass gave up.
- **Call graph.** Every call site now has exactly one edge, including calls in
  skipped or dead code. A test checks this against calls counted from the text
  of four real fused modules; v3.4.0 listed 506 of 1,360 in one of them. An
  indirect call through a table whose contents are not fully known is tagged
  `unsound-fallback` instead of `sound`.
- **Program points at guarded branches** were published at the first operator
  of the guard but already held the state after a branch not taken. They now
  carry the `pc` of the `br_if`.
- **`pentagon_facts`** gave an unsigned guard's constant with a sign, so
  `x <u -1` read as `x < -1`. It is now the unsigned value, and the facts no
  longer claim that both sides are non-negative.
- **`reachable_from_exports`** left out imports that a reachable function calls.
- **Taint findings** were missed when one arm of an `if` stored a secret and the
  other arm overwrote it, and when a secret decided an early return.
- **`param_ranges` no longer excludes real arguments** (#283, FEAT-036, since
  v2.2.0). A direct call inside an `if` or a typed `block`, a tail call, or a
  call in a loop that degrades on a later pass was not counted, so a function
  called with 5 and 100 could be reported as `[5, 5]`. A parameter is now
  narrowed only when every direct call in the bytecode was analysed and no
  caller degraded. Some ranges that were right become unknown.
- **The compliance-evidence bundle is back and can no longer go missing
  silently.** v3.4.0 shipped without `scry-<v>-compliance-evidence.tar.gz`
  (v3.3.0 had it): the release step ran rivet 0.22.0, which does not know the
  `verification` type, and it was `continue-on-error`. It now runs rivet
  0.43.3 (as CI does), a missing bundle fails the release job, and CI runs the
  bundle's three exports on every PR. Doing that exposed a rivet panic in the
  HTML export on a document title with an em-dash at byte 28 (rivet#1360); the
  remediation-guidance title uses a colon until that is fixed.
- **proof-audit's exit code 2 survives on wasip2.** With Rust 1.100,
  `main -> ExitCode` lowers to `wasi:cli/exit.exit(result)`, so
  `ExitCode::from(2)` reached the host as 1 under wasmtime 50.0.2. Every exit
  path now goes through `std::process::exit`, natively too.

### Known limits

- **A small module can take minutes.** scry has no limit on its own run time. A
  test function of 20 KB with 5000 locals and 2250 `if`s was not finished after
  100 seconds; one of 8 KB with 2000 locals and 900 `if`s took 76 seconds and
  513 MB. v3.4.0 did not finish the 8 KB one in 100 seconds. Run scry with a
  time limit on modules you do not know (FEAT-107).
- **A taint policy with a parameter or result number that no function has:** scry
  ignores that number without a message. Check the numbers in the policy.
- **scry does not validate the module.** It can accept one that a WebAssembly
  engine rejects. Run `wasm-tools validate` first.

## [3.4.0] — 2026-11-27

**Evidence an assessor can re-check.** The proof claims now say what CI does;
the Rocq proofs are a required check with a kernel axiom audit and a
trust-escape ledger; every primary asset, the MC/DC evidence included, is in
the cosign-signed manifest; every lockfile is committed and audited. The
release toolchain is pinned to Rust 1.100.0. Work in progress, not a
production claim.

The approved plan (`docs/release-plan-next.md`) put FEAT-105 and FEAT-109 in
v3.5.0. Both were finished on main before this tag, so they ship here, along
with FEAT-107's first slice. FEAT-107's remaining slices and FEAT-108 stay
with v3.5.0. FEAT-108 is waiting on a kill decision, since synth verifies 0 of
the 28 loops it classified.

This is the first release with static musl Linux binaries (FEAT-099). They
attach to the release when the build matrix finishes, a few minutes after the
tag.

### Added

- **North Star O3 input as a signed release asset** (FEAT-105, pulseengine.eu#393).
  Each release attaches `north-star-input.O3.json` (schema_version 1 of
  pulseengine.eu's `data/north-star/input.schema.json`), listed in the
  cosign-signed `SHA256SUMS.txt`. It carries three facts:
  - `proof_check_required`, read from the branch rules API when the release
    runs;
  - `axiom_audit` and `ledger`, read from the log of the "Rocq Formal Proofs"
    job of main's CI run on the tagged commit, together with whether their
    planted controls turned red.

  A missing input gives `ran: false`, never a zero. `proof-audit north-star`
  generates the file, and its tests use a recorded main job log and the
  vendored schema.
- **Trust-escape ledger** (FEAT-105 slice 3, #207). `proofs/trust-ledger.tsv`
  lists what scry's proofs rest on without proving: 10 generated rows (the
  Section `Variable`/`Hypothesis` premises of Poly.v, Reachable.v and
  StackBound.v, regenerated in CI and compared in both directions, plus any
  axiom the kernel audit reports, currently none) and 26 hand rows (each of
  the 20 Rocq files is a hand-written model of the Rust, 5 transfer families
  rest on a concrete γ-sweep only, with its width, and the rules_verus pin is
  an unmerged branch). `tools/proof-audit ledger` fails when a generated row
  is missing or stale, when a proof file has no hand-mirror row, or when a
  pull request grows the ledger without an `override` line naming the new
  count. Two more negative controls run in the `Rocq Formal Proofs` job: an
  unrecorded `Hypothesis` must fail the ledger, and a false lemma must be
  rejected by coqc.
- **Kernel axiom audit on every Rocq theorem** (FEAT-105 slice 2, #207). The
  `Rocq Formal Proofs` job now runs `Print Assumptions` on every `Theorem`,
  `Lemma`, `Corollary`, `Proposition`, `Fact`, `Remark` and `Example` under
  `proofs/rocq`, against the `.vo` files Bazel built. `tools/proof-audit`
  (Rust, std only) generates the audit file and fails unless every declared
  theorem is audited exactly once and every assumption it reports is in
  `proofs/rocq/axiom-allowlist.txt`, which is empty. On the current tree:
  declared 101, audited 101, axioms 0. A negative control in the same job
  compiles a planted `Axiom planted : False.` and requires the audit to fail
  on it (exit 1) on every run.
- **Unsigned bounds-check guards are refined** (FEAT-098). `local.get x;
  i32.const c; i32.lt_u|le_u|gt_u|ge_u; br_if` now bounds `x` on the edge
  where the comparison says `x <u c` / `x <=u c`, to `[0, c−1]` / `[0, c]`,
  and ONLY when that interval fits the non-negative half (`c <= 2^31`,
  resp. `c < 2^31`); the `x >=u c` / `x >u c` outcome is left alone because
  it admits the whole negative half. A local already known non-negative gets
  the full signed refinement on every edge (unsigned = signed there). The
  shipped body is width-parameterised and γ-swept at w=8 over every
  (op, c, x, prior); six mutants observed red, including the one that drops
  the side condition (127 constants fail without it at w=8).
  **Measured on scry_mcdc.wasm and reported because it did NOT move the
  numbers it was filed to move**: `>=3-local` linear points 0 → 0,
  `z := x + y` no-wrap-provable 0/14 → 0/14, OOB proven 55/8,772 (0.63%)
  unchanged. The operands at those sites are parameters and pointer
  arithmetic bounded by two-local guards (625 in the corpus) or by nothing —
  not by constants (388, now read). The refinement itself is real (program
  points 25,144 → 24,926 as the idiom collapses to one point per guard).
- **`AnalysisResult.wrap_gate_sites`** (library-only): every `z := x ± y` /
  `z := x + c` site the FEAT-057 wrap gate reached, with its converged
  outcome (Proven / Unproven / Aliased). `examples/poly_surface.rs` tallies
  it, names each unproven `z := x + y` site with its operand intervals, and
  prints the OOB proven rate — so FEAT-057's realization question and
  FEAT-069's rate are re-derivable from one run instead of quoted.
  `tools/guard-census.py` counts guard shapes in a `wasm-tools print` dump.

### Fixed

- **A WebAssembly component is refused instead of analysed as an empty module**
  (FEAT-107). `analyze()` read a component's bytes as a core module with no
  functions and returned success, so `scry-viz check` on relay's
  `falcon-flight-v1.142.wasm` printed "OK — 0 functions". It now returns
  `InvalidModule` and tells you to fuse the component first. After
  `meld fuse --reproducible`, the same file analyses as 29 functions, 237
  program points and 5 call edges.
- **Every lockfile is committed, enforced and audited.** `MODULE.bazel.lock`
  was gitignored; it is now committed. A new `.bazelrc` sets
  `common --lockfile_mode=error`, and `.bazelversion` pins Bazel 9.3.3, which
  bazelisk had resolved to "latest". Every cargo build, test, clippy and run in
  CI passes `--locked`. The cargo-deny job now checks three things: the
  Cargo workspace roots and the committed `Cargo.lock` files are the same set;
  each lock is current; and every lock is audited (it used to audit the root
  lock only, missing `crates/scry-mcdc` and `tools/proof-audit`). Planted
  controls prove each check can fail: a stale nested lock, an advisory in a
  nested lock (RUSTSEC-2021-0003), and a `bazel_dep` the Bazel lock has no
  checksum for. cargo-deny itself is pinned to 0.20.2 instead of "latest".
 A change to `Cargo.lock` now also needs
  `bazel mod deps --lockfile_mode=update`.
- **The release jobs build with Rust 1.100.0, not floating stable.** All four
  `dtolnay/rust-toolchain` uses in `release.yml` (build-binaries, release,
  mcdc-evidence, publish-pages) name `toolchain: 1.100.0`, the fleet release
  toolchain; 1.97 stays the MSRV floor. CI stays on stable.
- **The MC/DC evidence is inside the signed manifest** (FEAT-109, #237). The
  `mcdc-evidence` release job used to run after the release and upload its
  tarball once `SHA256SUMS.txt` was already signed, so it was the only primary
  asset with no integrity protection. It now runs before the release job and
  hands the tarball over as a workflow artifact; the release stages it with
  the other assets, so the manifest, its cosign bundle and the per-asset
  signature cover it. A new step after `gh release create` fails the release
  unless the published primary assets and the manifest are the same set, in
  both directions. Negative controls run locally against the step's own
  script: an extra published asset, each of four asset kinds dropped from the
  manifest, and an empty release each fail. Not yet exercised on a real tag.
  A failing evidence job now blocks the release instead of shipping one
  without evidence.
- **The proof claims say what CI does** (FEAT-104, #207). Five places said the
  Rocq and Verus proofs are "CI-gated" or re-checked "on every CI run"; both
  jobs are path-filtered, `continue-on-error: true` and not required checks.
  The wording now says so, and `claims.yaml` `PROOF-GATE-WORDING` binds it to
  that state in both directions.
- **The Rocq proofs are a required check** (FEAT-105 slice 1, #207). The Rocq
  job moved from `rocq-proofs.yml` (path-filtered to `proofs/**` and
  `MODULE.bazel`, `continue-on-error: true`) into `ci.yml` as `Rocq Formal
  Proofs`, with no path filter and no `continue-on-error`, and is listed in
  `.github/required-checks.txt`. Before, a PR that broke a proof merged green
  and a code-only PR never ran it. A planted false lemma fails the job's build
  step (`coqc failed ... Unable to unify "2" with "1"`, run 44628952211).
  Verus stays informational: it builds from an unmerged rules_verus branch.
  On 2026-11-22, `tools/check-required-checks.py` in live-ruleset mode
  reported that the file and ruleset 16891064 agree on 13 contexts.
- **zstd advisories removed from the dependency graph.** wasmtime's default
  `cache` feature pulled `wasmtime-internal-cache` -> zstd 0.13 / zstd-safe 7 /
  zstd-sys 2.0 (RUSTSEC-2026-0391, -0398, -0403, -0410, plus a run of unsound
  advisories), with no fix reachable on that line. The host harness never
  configures a module cache, so the workspace now takes wasmtime with
  `default-features = false` and wasmtime 48's full default feature set minus
  `cache`; zstd is gone from `Cargo.lock`. tokio 1.52.3 -> 1.54.1
  (RUSTSEC-2026-0386), crossbeam-epoch 0.9.18 -> 0.9.21 (RUSTSEC-2026-0204),
  chacha20 0.10.0 -> 0.10.2 (yanked).

### Removed

- **No Intel macOS binaries.** The `x86_64-apple-darwin` release target is
  gone (fleet-wide decision, 2026-11-20). Releases ship `scry-mcp` and
  `scry-viz` for `aarch64-apple-darwin` on macOS; Intel Macs can still build
  from source.

### Not promoted in this release

FEAT-098 to FEAT-103 ship as code on this tag, but their rivet status stays
`proposed`. Their acceptance criteria were recorded when each merged, and the
release plan requires a re-run before promotion; that re-run has not happened.
FEAT-099 (static musl binaries) can only be checked on a release run, and this
tag's run is its first.

### Falsification

This release is wrong if any of the following holds:

1. A module that analysed successfully under 3.3.0 returns an error from
   `analyze`, other than a WebAssembly component now being refused (FEAT-107
   slice 1, intended).
2. `north-star-input.O3.json` reports `proof_check_required: true` while
   "Rocq Formal Proofs" is missing from the required contexts of `main`'s
   branch rules on the tagged date.
3. A primary release asset is missing from `SHA256SUMS.txt`, or its hash does
   not match the file attached to the release.
4. A `*-linux-musl` binary from this release is dynamically linked.
5. The Pages site, after the deploy job reports success, serves an
   `index.html` other than the one that job built.

## [3.3.0] — 2026-09-03

**Agent-consumable scry.** Every feature here exists so a machine, not a
person, can consume a scry verdict: an MCP server, a query surface, a
versioned feed schema, a capability manifest as data, and citable obligation
anchors. The one precision fix (`br_if` on a bare value) is here because it is
what LLVM emits for the loops agents actually ask about.

### Added

- **`scry-sai-mcp` — an MCP server exposing scry to agents directly** (FEAT-066).
  Agents cannot run `cargo`; consuming scry meant shelling out or scraping a
  5.7 MB JSON. Tools: `analyze` (module → summary + counts) and `query`
  (FEAT-067 filters). Structured results, never HTML. **This is a NEW crate and
  its first publish** — v3.2.7's tree contained no `crates/scry-mcp`.
- **Query filters over `AnalysisResult`** (FEAT-067). Ask instead of scrape:
  "every site where kind=Top and op in (call_indirect, memory.grow)". The
  bounded slice of the FEAT-056 queryable-CPG idea — filtering and projection
  over the existing result, no new graph substrate.
- **`guidance.json` as a versioned contract** (FEAT-068). The v3.2.2 feed
  shipped un-versioned; it now carries an explicit `schema` field, per-class
  counts, and the module hash binding the feed to one exact module.
- **A machine-readable capability manifest** (FEAT-071). The dashboard stated
  scry's scope in prose — what is mechanized vs γ-sweep-validated, and what
  scry does NOT prove. An agent deciding whether to trust a verdict needs that
  as data. Rendered from the same constants as the page, so the two cannot
  drift.
- **Obligation anchors and the delta view** (FEAT-072). Every obligation in the
  rendered page carries `id="ob-<obligation_id>"` and a copyable deep link, so
  a verdict can be cited rather than described.
- **Self-adjudication harness** (FEAT-073). scry adjudicates scry across N
  consecutive commits of its own history, in observation mode. Purpose is
  evidence, not gating — and it earned its keep immediately by finding the
  identity churn recorded below.

### Improved

- **Guard refinement for `br_if` on a bare value** (FEAT-070). Refinement
  already handled `local.get X; i32.const c; <cmp>; br_if` and `i32.eqz`, but
  not `local.tee $x; br_if` — a branch on raw truthiness (implicit `≠ 0`),
  which is what LLVM emits for count-to-zero loops and therefore common in real
  bounds-check code.

### What this release does NOT give you

Stated here rather than left to be discovered:

- **Obligation identity is NOT yet stable across builds.** FEAT-073's first run
  measured **43–45% of function identities churning per build** (#123):
  `func_ident` inherits Rust's `17h<hex>` symbol disambiguator, so an unrelated
  edit destroys every obligation in the affected function. The anchors and the
  feed schema ship; the guarantee behind them does not. FEAT-064 and REQ-020
  moved to v3.4.0 for exactly this reason (#195) — cross-build citation is not
  yet reliable, and a consumer should treat an `obligation_id` as stable
  *within* a build only.
- **The MCP `verify` tool is structurally absent.** FEAT-065 adjudication was
  refuted pre-ship with six wrong-verdict paths (#122); exposing it would ship a
  verdict not worth acting on. Tracked as FEAT-094, gated on REQ-021.

### Falsification

This release is wrong if any of the following holds:

1. A module that analysed successfully under 3.2.7 now returns an error, or a
   different verdict set, from `analyze`.
2. An `obligation_id` cited from the dashboard does not resolve to the same site
   when the *same* module is re-analysed by the same build.
3. The MCP server returns a summary whose counts disagree with the
   `AnalysisResult` the same build produces for the same module.
4. `guidance.json` validates against its declared `schema` version while
   carrying a field that version does not define.

Limitation of (1), stated because it is the weakest of the four: the
before/after comparison is not corpus-wide. A consumer with a module set —
#126's reporter has offered theirs — would falsify it properly.


## [3.2.7] — 2026-08-27

Two fixes. Both were found by looking at what the project actually did rather
than at what it claimed, and one was found by running the artifact shipped
minutes earlier.

### Fixed — the shipped artifact now tells the truth about itself

- **The shipped component announced `scry 0.0.0`** (#152, FEAT-083). Found by
  running the SHIPPED v3.2.6 artifact minutes after cutting it — not 3.2.6, and
  not the 3.2.4 that #133 had been about.

  The mechanism is worth recording because the previous fix caused it. FEAT-076
  replaced a hand-maintained literal with `env!("CARGO_PKG_VERSION")`, which is
  correct under cargo. The shipped component is built by **Bazel**, and
  `rules_rust` populates `CARGO_PKG_VERSION` from the target's `version`
  attribute — which was absent, so it defaulted to `0.0.0`. A fix that is right
  for one build system and silently wrong for the one that ships.

  Fixed in three layers, because the source-level assertion had become
  tautological (`SCRY_VERSION == env!("CARGO_PKG_VERSION")` where the constant
  IS that env): the Bazel target now carries `version`, `claims.yaml` pins the
  literal, and CI byte-checks the **built artifact** with `grep -qaF` — the `-a`
  matters, since without it the check passed on both the fixed and the broken
  wasm.

### Fixed — CI

- **Clippy ran on 4 of 12 crates** (#157, FEAT-086), the same defect as #141's
  Test job one gate over. Two live clippy errors existed on main that the job
  could not see. Both gates are now widened, and the coverage guard checks
  **both** rather than one.

  The guard's first version scraped the workflow with `awk` ranges that chained
  across the whole file, so its two lists came out identical — it could not
  detect the drift it existed for, and printed `FIRES` under mutation with the
  wrong attribution. Replaced with a YAML-parsing checker shipping a
  `--self-test` that CI runs BEFORE the real check.

  Recorded plainly: **the implementation merged as PR #159 titled
  "FEAT-086 (#157)" while no such artifact existed.** It was filed after the
  fact (#160). `rivet validate` cannot catch that — it validates artifacts that
  exist, not references to ones that do not. That gap is what #161's commit
  traceability now closes.


## [3.2.6] — 2026-08-26

Five fixes, three of which were things quietly WRONG rather than missing. All
five were found by inspecting what the project actually did — running the
released artifact, reading CI logs, re-measuring a claim — not by the fixture
suite.

### Fixed — CI (the one that changes what every other green means)

- **CI never ran 81% of the test suite** (#141, FEAT-080). The Test job ran
  `cargo test` on FOUR packages; `scry-sai-core` — the analyzer itself — was not
  among them. 222 of 273 workspace tests never executed: nine of twelve
  published crates, eight of ten abstract domains, all of scry-viz, and every
  regression oracle recently added. A green Test check meant "host-tests,
  provenance, taint and octagon pass", not "the analyzer works".

  Fixed in two parts, because fixing it once is not enough: the nine missing
  packages are added, AND a guard fails the job — naming the crate — if any
  publishable crate is absent from a `cargo test` invocation. The guard is
  mutation-checked; a guard that cannot fail is the same defect one level up.
  It also went red on its own first run (a dynamic regex that survived BSD grep
  and not GNU grep) and was rewritten without one — it failed CLOSED, which is
  why that was visible in one run instead of hiding.

  Confirmed in CI on main, not merely locally: the Test job now executes
  **322 tests** against the 51 it ran before.

### Fixed — release machinery

- **The release machinery stopped failing silently** (#132/#133, FEAT-076).
  `SCRY_VERSION` was a hand-maintained literal the v3.2.5 bump missed, so the
  shipped 3.2.5 component reported itself as "scry 3.2.4" — and consumers
  identify the producing analyzer from that string. Now derived from
  `env!("CARGO_PKG_VERSION")`.

  The FEAT-072 delta view also never rendered on Pages and said nothing about
  it: a shallow checkout left no tags, and `grep` returns 1 on empty input under
  GitHub's default `bash -e`, so the step aborted BEFORE the message it was
  written to print. Every exit path now prints a `DELTA-STEP:` status line.

### Fixed — analysis honesty

- **Every havoc'd region now records a gap** (#121, FEAT-079). A typed region
  with an empty write set and no call vanished with no record of any kind — no
  trap check, no gap, no advisory. That was a hole in REQ-017's invariant (the
  analyzer was MAXIMALLY conservative and said nothing at all), a one-line
  laundering vector (wrapping a flagged expression in a typed block removed it
  from the report entirely), and a source of wrong downstream verdicts.

  Measured on scry's own module: gaps 2046 -> 2100. Those 54 regions were always
  being havoc'd; they were simply never disclosed. **The number rising is
  visibility, not regression.**

### Fixed — identity

- **Function identity survives v0 Rust mangling** (#144, FEAT-082). FEAT-077
  (below) stripped only the LEGACY disambiguator. A downstream consumer reported
  their target is v0-mangled, where the disambiguator is a crate-level
  `Cs<base62>_` near the front — so on the module that most needed a stable join
  key, the fix gave none. Measured: identity churned `217a5de8eb443492` vs
  `d32b864664215709`. Legacy behaviour is unchanged, regression-pinned.

### Security / dependencies

- **wasmtime 45 -> 47** (#116, FEAT-078), clearing **four of five** standing
  advisory ignores: RUSTSEC-2026-0182, -0188, -0190, -0222. Measured with a
  control — at wasmtime 45 zero ignores were stale, so the bump is what cleared
  them rather than their having been stale already. RUSTSEC-2026-0204 survives
  (crossbeam-epoch 0.9.18) and its comment now names what would actually clear
  it. No API churn: the harness compiles unmodified.


### Added — scry-sai-core

- **FEAT-077 (scry#123): two-tier function identity.** `func_ident` — the
  first component of `obligation_id` / `site_key` / `group_key` — no longer
  hashes Rust's legacy-mangling symbol disambiguator (`17h<16 hex>E`), which
  derives from crate metadata and re-rolls on any upstream edit (measured:
  raw-name survival 54.8% across an unrelated one-commit edit, 54.9% across an
  own-body edit — the identity was destroyed by the very edit it exists to
  survive). A name whose disambiguator-stripped form is UNIQUE within the
  module uses the stripped name (measured 100% stable across both edit kinds);
  a shared stripped form (dependency generics — 37.8% of functions, none of
  scry's own) falls back to the raw name and the advisory is marked with the
  new `Advisory::id_build_local` flag: unique within this build, not
  comparable across builds. Names with no disambiguator, export names, and the
  body-shape-hash fallback are byte-identical to v3.2.5 (regression-pinned).

### Changed — scry-sai-viz

- **Guidance feed schema v3** (FEAT-077): every advisory now carries
  `id_build_local`; the HTML guidance row shows a `build-local id` badge; the
  FEAT-072 delta view carries a per-row `build_local` flag, a
  `build_local_sites` summary count (JSON + page), and discloses that a
  build-local site vanishing/appearing between builds is expected identity
  churn, not evidence a site came or went.

### Falsification

This release is wrong if a module that analysed successfully under 3.2.5 now
returns an error or a different verdict set, or if the gap-count increase
reflects anything other than previously-silent havoc'd regions. The gap delta
was measured on ONE module (scry's own); a corpus-wide before/after would
falsify it properly.

It is also wrong if the CI guard can be satisfied while a publishable crate goes
untested — it was mutation-checked against one crate, not all twelve.

### Known issues shipped

- **#130** — `main` has no `required_status_checks`, so the CI gate is advisory.
  Every merge in this release was verified by hand instead. Needs repo-admin.
- **#128** — an operand-stack defect in `func.wast`, unmasked by the v3.2.5 panic
  fix. Cause deliberately recorded as uncharacterised rather than guessed.
- **#123** — obligation identity still churns ~26% per build, down from ~48%.
  The residual is the collision population, which is MARKED `id_build_local`
  rather than hidden.

## [3.2.5] — 2026-08-21

Issue-driven patch, cut ahead of v3.3.0. Both defects were reported by a user
running the RELEASED 3.2.4 artifact over a 468-module real-world corpus — not
found by the fixture suite. Both turned out to be a correct helper existing and
the call site not using it.

### Fixed — scry-sai-core

- **`analyze` no longer panics on a branch to the function label** (#125,
  FEAT-074). `Interp::target()` resolved a branch's label with
  `saturating_sub` and then INDEXED; the label stack is pushed only on
  *entering* a block/loop/if, so the function body's own implicit label is
  never on it and `br 0` at function top level indexed an empty slice. A panic
  inside the component traps the guest, so the host received neither arm of
  `result<analysis-result, analyze-error>` — bypassing the interface's own
  channel for "I could not analyse this". 2 of 281 analysed corpus modules hit
  this deterministically.

  The same line held a second defect: when the clamp did *not* panic it sent a
  branch that exits the function into the OUTERMOST region's label, recording a
  state that never arrives there. `checked_sub` fixes both — reaching past every
  enclosing region means the function label, which is a return.

  Verified before/after on the two spec-suite sources the reporter named: both
  panicked before; after, `unwind.wast` analyses cleanly (49 functions, 100
  program points) and `func.wast` returns a structured error. No precision or
  soundness change on real code — the same 8.2 MB compiler-emitted module gives
  identical results through both analyzers (8530 advisories, 6490 trap checks,
  28 proven-safe, 6462 potential-trap).

- **Every diagnostic that names an operator now names it** (#126, FEAT-075).
  579 fallbacks in the corpus said only `<unsupported>` — the largest bucket,
  larger than any named operator. `op_report_name()` already falls back to the
  operator's Debug variant name and was already wired into the *gap* records;
  the *diagnostics* used the lower-level `op_name()`, so the two surfaces
  disagreed about the same event at the same pc. Fixed at both defective sites:
  the interpreter's unsoundness fallback and the taint pass's "operator not
  modelled" (whose trigger *is* an unmodelled operator, so it printed the
  placeholder for exactly the population it describes).

  Treated as a REQ-017 defect rather than a cosmetic one: "no silent ⊤" is not
  met by a record that announces a degradation without identifying its cause,
  and an unnameable fallback is *worse* than silence for an agent, which cannot
  ask a follow-up question.

  This NAMES the operators; it does not MODEL any of them. The operator ranking
  behind #126 (nop/drop/unreachable, the bitwise/shift family, select) is
  precision work for a later release.

### Known issues

- #128 — fixing the panic unmasked a pre-existing operand-stack defect in
  `func.wast` that the crash was hiding: `Internal("i32 binop with single
  operand")`. It takes the `analyze-error` channel correctly, so it is a defect
  rather than a crash. Two hypotheses were tested and refuted, so its cause is
  recorded as uncharacterised rather than guessed at.

### Falsification

This release is wrong if a module that analysed successfully under 3.2.4 now
returns an error or a different verdict set. The A/B above tested exactly one
module; a corpus-wide before/after would falsify it properly, and #126's
reporter has offered to re-run theirs.

## [3.2.4] — 2026-07-15

Fix (final page-size pass): after v3.2.3 the deployed `self-analysis.html` was
still ~4.9 MB — capping *program points* alone wasn't enough. The other flat
sections (Diagnostics ~1.7 MB, Call graph ~1.7 MB, Trap checks, Functions, gaps,
handle/float/pentagon facts) render one row per entry and scry-on-scry produces
thousands of each.

### Fixed — scry-viz

- **Every flat list/table section is now capped** (`SECTION_ROW_CAP` = 100 rows +
  a "showing N of M" note): Diagnostics, Call graph (edge table), Trap checks
  (POTENTIAL-TRAPs shown first so the cap never hides one), Functions, gaps,
  handle faults, float facts, relational guards.
- **The call-graph diagram is skipped for large graphs** — a Mermaid source of
  thousands of edges was itself ~1.7 MB.
- **New comprehensive test** `all_flat_sections_capped_page_stays_small` blows up
  *every* section to 4,000 entries and asserts the page stays <1 MB — the check
  that would have caught the v3.2.2/v3.2.3 partial fixes. The actionable subset of
  every section remains available un-capped in the `guidance.json` feed.

## [3.2.3] — 2026-07-15

Fix: **the v3.2.2 program-points cap was per-function only**, so scry-on-scry's
~800 functions still produced a ~10 MB `self-analysis.html` (800 × 20 rows).

### Fixed — scry-viz

- Program points now render a **cheap one-row summary for every function**, and a
  detailed per-point table only for the first `FUNCS_WITH_DETAIL_CAP` (12)
  functions — so the page stays well under 1 MB regardless of function count.
- The page-size test now synthesizes points across **many functions** (500 × 30),
  not just many points in one function, so this regression is caught.
- Corrected an inaccurate cap note: the capped per-point rows are scry's library
  `AnalysisResult` output, not the `guidance.json` feed (which carries advisories
  + trap verdicts, not per-point invariants).

## [3.2.2] — 2026-07-15

Headline: **make the dashboard readable.** A four-persona review of the deployed
GitHub Pages dashboard (assessor, AI-agent, skeptic, first-time engineer) found
it unusable — an 18.8 MB self-analysis page, an inverted pyramid, no structured
feed, and no legible scope. This release fixes the `scry-viz` output. No analyzer
change.

### Changed — scry-viz dashboard

- **Capped the Program points section** — was ~90% of the page bytes (the 18.8 MB
  culprit). Each function now shows a summary + the first 20 points + a pointer to
  the JSON feed; the whole HTML stays well under 1 MB (test-enforced).
- **Collapsed the Guidance boilerplate** — every DefiniteFault in full (proven
  bugs are never elided), other classes capped with a "… and N more" pointer, so
  the real fixes no longer drown under thousands of identical rows.
- **Retitled** from "verification dashboard" to **"scry — a sound static analyzer
  for WebAssembly"**, with a lead that states what it catches and the soundness
  caveat: **⊤ / POTENTIAL-TRAP mean "unknown", never "safe".**
- **New Scope & limitations block** — the mechanized-vs-γ-sweep-validated evidence
  distinction, and what scry does NOT prove (no WasmCert-Coq import yet;
  official-semantics proof covers `i32.add` only; memory content singleton-i32
  only; not a qualified tool — no TQL/TCL claim).

### Added — structured guidance feed

- **`scry-viz::render_guidance_json`** + a `<stem>.guidance.json` written alongside
  the HTML (and emitted + sanity-checked in `release.yml`): the full, un-capped
  advisories + trap verdicts as machine-consumable JSON — the structured-primary
  feed an AI agent should consume instead of scraping HTML.

### Notes

- FEAT-057 slice-2 reframed (rivet): a straight-line polyhedra pass is near-vacuous
  over Wasm's wrapping i32 (general-coefficient facts need no-wrap → bounds →
  guards → the fixpoint), so the polyhedra body is scoped to a fixpoint-integration
  arc, tracked honestly rather than shipped vacuous.

## [3.2.1] — 2026-07-11

Headline: **make the new memory tracking visible.** FEAT-062 surfaces FEAT-058's
content-sensitive memory into the analysis output and the scry-viz dashboard —
before this, segmentation was only visible *indirectly* via tighter loaded-value
intervals. Additive / library-only observability; no analysis change.

### Added — FEAT-062 (REQ-013, REQ-019) — surface + visualize memory content

- `ProgramPoint.memory: Vec<MemSegment>` (new public `MemSegment` type): the
  segmentation's `[lo,hi) → interval` cells at each pc, snapshotted like
  `relational` / `operand_stack`. Library-only (WIT / frozen-JSON mirror
  unchanged); feeds FEAT-054 (WIT surfacing for non-Rust consumers).
- **scry-viz**: a new **"memory (offset → value)"** column in the program-points
  table — a stored i32 renders as `@offset=value`; no tracked content shows ⊤.
  The GitHub Pages dashboard now shows tracked linear-memory content.

### Soundness

- Read-only surfacing — a faithful projection of what the FEAT-058 fixpoint
  already computes. No new analysis, no new claims, no soundness risk. Verified:
  `feat062_memory_content_surfaced_in_points` (core), `renders_memory_content_cell`
  (viz).

## [3.2.0] — 2026-07-11

Headline: **"Content-sensitive memory"** — scry stops treating linear memory as
one havoc'd ⊤ blob and starts tracking the **values stored at individual
offsets**. First of the two big-domain-bet releases (v3.2 segmentation → v3.3
polyhedra), FEAT-058 (REQ-019). Additive / library-only.

### Added — FEAT-058 (REQ-019, DD-018) — linear-memory segmentation

- New published crate **`scry-sai-segment`** (the 11th `scry-sai-*` crate): a
  pure, Wasm-agnostic content-sensitive memory abstraction — an ordered map from
  byte offsets to `scry-interval` content, with `top / leq / join / widen /
  strong+weak store / load` via a boundary-walk range algebra.
- **Wired into the interpreter** (`scry-analyze-core`): an `i32.store` of a
  bounded value to a **singleton in-bounds** address is recorded; an `i32.load`
  at that address returns the tracked interval instead of ⊤ — the struct-field /
  spill round-trip. The memory abstraction rides the CFG fixpoint in lockstep
  with the octagon (joined at every merge, widened at every loop header).

### Soundness

- **Type-punning keystone:** every store first invalidates the overlapping byte
  window `[a−7, a+w)` to ⊤, so no stale or mis-punned cell of any width survives
  an overlapping write. Any call, degrade, havoc, or non-singleton / other-width
  / unknown address forgets or ⊤s content.
- **Mechanized:** `proofs/rocq/Segment.v` (admit-free, `//proofs/rocq:segment_test`)
  proves the constraint-function join / order / strong+weak store / load γ-sound.
- **γ-sweep:** the crate exhaustively enumerates concrete memories to falsify the
  lattice laws + store/load soundness (10 tests).
- Two independent **clean-room** reviews (the pure domain, and the fixpoint
  wiring) each **CONFIRMED SOUND** — no under-approximation; every octagon-merge
  site verified to merge memory in lockstep.

### Scope (honest)

- Content is tracked for **singleton in-bounds i32 (4-byte)** accesses. A
  loop-range (non-singleton) fill is soundly **invalidated to ⊤**, not recorded —
  recording range content needs stride/alignment integration (FEAT-037) and is
  deferred to **FEAT-061**. FEAT-058's original range-fill AC is explicitly marked
  deferred; v3.2.0 does not claim it.

### Falsification

- An `i32.store; i32.load` at the same singleton in-bounds address must yield the
  stored interval, not ⊤ (`feat058_store_then_load_round_trips`). An overlapping
  wider store, or an intervening call, must make the later load ⊤ — a retained
  `[42,42]` would be **unsound** (`feat058_overlapping_wider_store_invalidates`,
  `feat058_call_forgets_memory`). `Segment.v` must build with 0 admits / 0 axioms.

## [3.1.0] — 2026-07-08

Headline: **"Actionable"** — scry stops at *reporting* sound findings and starts
telling a human or an AI agent **what to do about them**. The arc: observable
(v2.6) → prove-safety (v2.7) → qualifiable (v3.0) → **actionable (v3.1)**. Three
features (FEAT-059/060/055), all additive / library-only.

### Added — FEAT-059 (REQ-018) — remediation advisory engine

- `AnalysisResult.advisories`: a ranked `Vec<Advisory>` synthesised from the
  sound findings (gaps, trap_checks, handle_findings, stack bound). Each advisory
  carries a location, an **actionability class**, a rationale, a suggested
  action, and a **verification oracle**. The honesty split is the load-bearing
  design — a sound tool must not overclaim a fix:
  - `DefiniteFault` (proven bug → fix it),
  - `UnprovenObligation` (POTENTIAL-TRAP → prove/guard it, **not** "it's a bug"),
  - `PrecisionGap` (⊤ degradation → restructure / accept),
  - `LeverageableFact` (PROVEN-SAFE → a defensive check you may soundly elide).
  Pure synthesis over already-sound results — no new unsoundness; ranked
  faults-first. Clean-room CONFIRMED HONEST (no overclaim across all classes).

### Added — FEAT-060 (REQ-018) — AI-agent + human guidance surfaces

- Humans: a scry-viz **Guidance** panel (grouped by class, summarised, faults
  first). Agents: `docs/remediation-guidance-v1.md` — the stable advisory schema
  + the **fix-verify loop** (apply the action → re-run scry → the verification
  oracle confirms the finding cleared / a trap_check flips to ProvenSafe),
  closing `oracle-gate-a-change` against a *sound* checker. Structured-primary
  (TE-011): agents consume the records, not the HTML.

### Added — FEAT-055 (REQ-018) — candidate counterexamples

- Each `UnprovenObligation` advisory carries an optional `Counterexample` — the
  candidate operand assignment that would trigger the trap (`divisor = 0`;
  `dividend = INT_MIN` + `divisor = -1`; `address = <memory size>`). A ready
  repro / regression-test seed. HONESTLY labelled **candidate**: derived from the
  over-approximating abstract state, so it is not a proof the trap is reachable
  (confirming reachability is the deferred full-symbolic tier).

### Posture

- All three are library-only `AnalysisResult` additions (`advisories`, plus the
  `Advisory`/`AdvisoryClass`/`Counterexample` types); the `scry.wit` interface
  and the frozen v1 invariant-JSON contract are unchanged. No new crates.
- **Falsification statement.** scry claims its guidance never overclaims: a
  `DefiniteFault` is only ever a proven bug, an `UnprovenObligation` is never
  labelled a bug, a `LeverageableFact` only ever cites a proven-safe property,
  and a counterexample is labelled a candidate (not a reachability proof). FALSE
  if any advisory promotes an unproven finding to a definite fault, cites a
  not-proven property as leverageable, or presents a candidate counterexample as
  a confirmed trigger. The advisory engine was clean-room-audited for exactly
  these overclaims (verdict: CONFIRMED HONEST; one oracle-ambiguity nit fixed).

## [3.0.0] — 2026-07-01

Headline: **"Qualifiable + differentiated"** — the strategic release. scry gains
an IEEE-754 float domain, proves its `i32.add` sound against the OFFICIAL
wrapping Wasm semantics, becomes the first sound analyzer to model
Component-Model handle lifetimes, and ships an assessor-facing tool-qualification
dossier. Four features (FEAT-047/048/049/050).

### Added — FEAT-047 (REQ-015, AC-022) — IEEE-754 float domain

- New zero-dep crate **`scry-sai-float`**: a sound f32/f64 abstraction (interval
  `[lo,hi]` with `±∞` bounds + a `nan` flag). Round-to-nearest-aware transfers
  (`add/sub/mul/neg/abs`): `f64` needs no widening (RN monotone + exact
  endpoints), `f32` snaps outward onto the f32 grid + coerces operands; `±∞`/NaN
  via a 4-corner hull (incl. interior `0·∞`). Exhaustive γ-sweep at f32+f64;
  admit-free Rocq `Float.v` (lattice). Straight-line `compute_float_facts` pass →
  library-only `AnalysisResult.float_facts`. Closes the scope hole where float
  arithmetic was un-analyzed.

### Added — FEAT-048 (REQ-002, G-005, TE-004) — mechanized soundness vs official semantics

- **`proofs/rocq/WrapAdd.v`** (admit-free): scry's shipped `i32_add` is sound
  against the OFFICIAL two's-complement wraparound semantics (`(z+2³¹) mod 2³² −
  2³¹`), INCLUDING the wrap case — closing the REQ-002 "no-wrap only" gap. The
  widen-to-⊤ branch is sound because ⊤ = all i32; the exact branch because an
  in-range sum cannot wrap. (Models the semantics WasmCert-Coq mechanizes; a
  literal WasmCert-Coq import remains deferred, per the dossier's honesty note.)
- The recorded-false Verus join proof is confirmed repaired to the semantic
  γ-equality statement (CI-verified).

### Added — FEAT-049 (REQ-003, MF-007) — Component-Model handle-state (the moat)

- New zero-dep crate **`scry-sai-handle`**: an affine handle-state lattice
  (`Alive`/`Dropped`/`Top`) with drop/use transitions; admit-free Rocq
  `Handle.v`. `compute_handle_findings` tracks handle locals across the
  canonical-ABI `[resource-drop]` / `[method]` call sites and reports DEFINITE
  use-after-drop / double-drop on `AnalysisResult.handle_findings`. Conservative
  at control flow (no false report). The first sound Component-Model
  handle-lifetime analysis (MF-007).

### Added — FEAT-050 (G-005, CA-011) — tool-qualification dossier

- **`docs/qualification-dossier-v1.md`**: maps every DO-330 TQL-5 and ISO
  26262-8 §11 (derives TCL1) objective to a concrete scry artifact — the 17
  admit-free Rocq proofs, the semantic Verus proof, the MC/DC gate, the live
  kill-criteria, and the FEAT-040 gap report as the per-artifact scope oracle.
  Honesty-first: test-/γ-sweep-validated evidence is labelled distinctly from
  mechanized proof; an adversarial overclaim audit caught and fixed three
  config-row overstatements before merge.

### Posture

- FEAT-047/049 are library-only `AnalysisResult` fields (`float_facts`,
  `handle_findings`); `scry.wit` + the frozen v1 invariant-JSON contract are
  unchanged. Two new crates (`scry-sai-float`, `scry-sai-handle`) join the
  crates.io `scry-sai-*` namespace.
- **Falsification statement.** scry claims: every float interval
  over-approximates the IEEE-754 result (incl. rounding/NaN/±∞); `i32_add` is
  machine-proven sound vs the official wrapping semantics (`WrapAdd.v`); every
  reported handle fault is a definite use-after-drop / double-drop; and the
  qualification dossier cites only artifacts that exist and are admit-free. FALSE
  if any concrete float op escapes its interval, if `WrapAdd.v` does not hold, if
  a handle fault is reported for a not-provably-dropped handle, or if any
  dossier "mechanized" claim lacks a backing admit-free artifact. Each feature
  passed an adversarial clean-room (FEAT-047's γ-sweep found four real numerical
  bugs; the dossier audit found three overclaims — all fixed before merge).

## [2.7.0] — 2026-06-30

Headline: **"Prove safety" — scry's first runtime-error verdicts.** The
Astrée/Polyspace-style PROVEN-SAFE vs POTENTIAL-TRAP judgement scry entirely
lacked (MF-006), built on a new cheap relational domain. Three features
(FEAT-044/045/046).

### Added — FEAT-044 (REQ-014, AC-014) — Pentagons domain

- New zero-dep `#![no_std]` crate **`scry-sai-pentagon`** (Logozzo–Fähndrich):
  per-variable intervals + a strict-less-than matrix, with the
  interval-recovering join. The cheap relational layer (`index < length`)
  behind OOB detection. Admit-free Rocq (`proofs/rocq/Pentagon.v`) for the join,
  order, and `close` derivations; exhaustive γ-sweep tests.
- `close()` returns canonical ⊥ on a strict cycle (self-loop after transitive
  closure) before interval tightening — without that guard a cycle drives the
  bounds toward the ±∞ sentinels ~2⁶³ steps (found by the soundness gate).
- Analyzer pass `compute_pentagon_facts` records the `x < bound` guards from
  `local.get i; (local.get j | const); lt_u/lt_s; if`, library-only on
  `AnalysisResult.pentagon_facts`.

### Added — FEAT-045 (REQ-014, MF-006) — division/overflow trap detection

- Every `i32/i64.div_s/div_u/rem_s/rem_u` reached by the interval interpreter
  gets a `DivByZero` verdict; every `div_s` additionally a `SignedOverflow`
  verdict. `ProvenSafe` only when the divisor interval excludes `0` (resp. the
  dividend excludes `INT_MIN` OR the divisor excludes `-1`); else
  `PotentialTrap`. Surfaced on `AnalysisResult.trap_checks`.
- Modelling div/rem in the interpreter (was the unsupported-op fallback) **stops
  a division from degrading the whole function to ⊤**.
- SOUNDNESS (clean-room): per-pass verdicts are reconciled per `(func, pc, kind)`
  with `PotentialTrap` dominating `ProvenSafe` — a div in a loop body no longer
  keeps a stale `ProvenSafe` from a pre-widening iterate.

### Added — FEAT-046 (REQ-014, MF-006) — out-of-bounds memory trap detection

- Every load/store gets an `OutOfBounds` verdict. `ProvenSafe` only when the
  effective address (operand interval + `memarg.offset`) provably fits:
  `addr ≥ 0` and `addr_hi + width ≤ size_bytes`, where `size_bytes` is the
  memory's GUARANTEED size (initial pages × 64 KiB) — a sound floor since memory
  only grows. Reuses the FEAT-045 reconciliation.
- The 4 modelled ops (`i32/i64.load/store`) get precise verdicts; every other
  load/store (narrow / float / degraded-state) gets `PotentialTrap` — never
  silently dropped.

### Posture

- All three are library-only `AnalysisResult` fields (`pentagon_facts`,
  `trap_checks`); the `scry.wit` interface and the frozen v1 invariant-JSON
  contract are unchanged. scry-viz gained relational-guard + trap-check panels.
- Trap verdicts only ever move toward conservatism (`ProvenSafe` only when
  proven); precision over-approximations (loop-widened divisors/addresses,
  imported/growable memory, narrow/float widths) are sound `PotentialTrap`s.
- **Falsification statement.** scry claims a `ProvenSafe` div/rem never traps on
  div-by-zero (resp. `INT_MIN/-1`), and a `ProvenSafe` load/store never accesses
  out of bounds, on any concrete run. FALSE if any `.wat` has a `ProvenSafe`
  operator that traps at runtime. Each feature was driven through an adversarial
  clean-room (FEAT-044 found a `close` non-termination; FEAT-045 found a
  loop-carried stale `ProvenSafe`; both fixed with regressions before merge).

## [2.6.0] — 2026-06-30

Headline: **"Make the analysis observable" — and harden the shadow-stack bound.**
Four features land the v2.6.0 release (FEAT-040..043): scry stops emitting ⊤ as
silence (machine-readable gap records), surfaces the relational octagon
invariants it already proves, widens loops to syntactic thresholds, and weights
the worst-case shadow-stack bound by the *resolved* `call_indirect` target set —
the latter hardened against six independently-found soundness holes.

### Added — FEAT-040 (traces REQ-017, evaluates TE-011) — observability

- **Machine-readable gap records.** `AnalysisResult` carries an explicit
  `gaps: Vec<Gap>` — `Gap { func_index, pc, op, kind }` with
  `GapKind ∈ {UnsupportedOp, UnmodeledBranch, UnmodeledMemoryAddress,
  UnmodeledControlFlow}` — emitted at every site where a fact degrades to ⊤
  (unsupported op, `BrTable`, non-i32 memory address, havocked region with a
  write or a call). No conservative site is silently omitted: `scrub_to_top`
  now *requires* a `Gap`. Library-only field; a scry-viz gaps panel renders the
  records and an aggregated count beside the SVG.

### Added — FEAT-041 (traces REQ-016) — relational output

- **Relational octagon invariants surfaced.** `ProgramPoint` carries
  `relational: Vec<RelationalConstraint>` — the difference / sum bounds
  (`RelKind ∈ {Diff, Sum}`) read off the strong-closed DBM, not just the unary
  interval projection. Cashes in the v1.4–v1.9 octagon arc. Sound by
  construction (the constraints are the closed DBM scry already proves).

### Added — FEAT-042 (traces REQ-016) — precision

- **Widening with thresholds.** Loop-header widening snaps to the nearest
  enclosing syntactic threshold (constants + guard bounds in scope) before
  falling to ±∞, recovering loop bounds the fixed iterate-then-widen
  over-approximated to ⊤. Sound (widening still terminates).

### Changed — FEAT-043 (traces REQ-001, G-005, FEAT-021, DD-016 slice-3) — SOUNDNESS

- **Shadow-stack bound weighted by resolved `call_indirect` targets.** For a
  function scry interprets with no gap, the worst-case longest-path is weighted
  by the *resolved* table-0 target set (FEAT-006 index-interval resolution)
  instead of the whole table — a precision win over slice-1/2.
- **Six soundness holes found by adversarial clean-room and closed** (each could
  report a finite `Bytes(n)` *below* the true peak — the cardinal error):
  1. `call_ref` / `return_call_ref` ⇒ `Unknown` (unenumerable callee).
  2. A havocked region containing a call records a gap, so its callee is not
     dropped from the resolved set.
  3. `call_indirect` against a **non-zero table** or a **growable** table-0 ⇒
     `Unknown`.
  4. A **runtime `table.set`/`copy`/`fill`/`init`/`grow`** on table 0 demotes it
     to contents-unknown ⇒ `Unknown` (the static elem shape is only the
     *initial* contents).
  5. A **host-writable** table 0 — **imported** or **exported** — demotes to
     contents-unknown ⇒ `Unknown` (the host can install an arbitrary-frame
     callee with no `table.*` opcode scry can see).
  6. A **constant SP decrement inside a loop body** with no per-iteration
     restore ⇒ `Unbounded` (`detect_frame` was control-flow-insensitive; the
     live frame is `frame × trip_count` — the alloca-in-a-loop pattern). A
     per-iteration *balanced* alloc/free keeps the finite single-frame bound.

### Posture

- FEAT-040/041 are library-only `AnalysisResult`/`ProgramPoint` fields; the
  `scry.wit` interface and the frozen v1 invariant-JSON contract are unchanged.
  FEAT-043 only ever *raises* a reported bound (`Bytes` → `Unknown`/`Unbounded`)
  where it was unsound; it never lowers one.
- **Falsification statement.** scry claims `stack_usage.max_stack_bytes` is a
  sound UPPER bound on the true peak `__stack_pointer` usage across all reachable
  functions, and that every gap-degraded analysis site appears as an explicit
  `Gap`. FALSE if any `.wat` exhibits a runtime peak shadow-stack strictly
  greater than a finite reported `Bytes(n)`, or reaches ⊤ at a site with no
  emitted `Gap`. Falsifier for the bound: a module with a host-/loop-/indirect-
  dispatched callee whose measured peak exceeds the reported finite bound.
- Three independent cold clean-room agents drove the FEAT-043 fixes; the final
  pass confirmed the remaining surface sound (probes on direct imports, split
  prologues, nested/dynamic decrements, recursion-through-indirect).

## [2.5.0] — 2026-06-27

Headline: **`reachable_from_exports` is now sound in the OPEN world (FEAT-039,
scry#71).** Fixes a latent under-approximation: a function reachable only via an
escaped funcref was wrongly omitted, making the SCRY-001 "prune the complement"
contract unsound outside a closed module.

### Fixed — FEAT-039 (traces REQ-001, REQ-011, G-005, FEAT-034) — SOUNDNESS

- **`reachable_from_exports` could under-approximate** (present since FEAT-022).
  A function reachable only through an escaped funcref — placed in an **exported
  funcref table** (with no in-module `call_indirect`), held in an **exported
  funcref global**, or **passed as a funcref to an imported function** — was
  omitted from the set, even though the host or an import can dispatch it.
  Pruning the complement (synth#383 / VCR-MEM-001 shadow-stack reservation)
  could then drop a genuinely reachable function. Now: when funcrefs can escape
  (the FEAT-036 `callers_fully_known` predicate is false — i.e. the module has a
  table or any `ref.func`), every **address-taken** function (every `ref.func`
  target in a body / global init / element item, and every element-segment-named
  function) is added as a reachability **root**, keeping the result a sound
  superset.
- The original "consume `closed_world`" framing was disproved: gating on
  `closed_world` alone is **insufficient** (an exported funcref table leaks with
  `closed_world == true`). The correct gate is the funcref-escape predicate.
- **Precision retained**: in a provably closed-and-escape-free module (no table,
  no `ref.func`), the tight exports+start seed is kept — a genuinely dead
  function is still pruned.

### Posture

- Soundness fix (the reported set only grows where it was unsound); the consumer
  contract (SCRY-001) is now honored in the open world. No API / WIT / frozen-
  JSON-contract change.
- **Falsification statement.** scry claims every function callable on some
  concrete run from a host/import/export entry is in `reachable_from_exports`.
  FALSE if a function reachable via any funcref-dispatch path is absent.
  Falsifier: a `.wat` whose function runs at runtime (host `call_indirect` on an
  exported table, etc.) but is not in the set.

## [2.4.0] — 2026-06-27

Headline: **`memory.size` / `memory.grow` modelled; verified `bounded_memory`
makes `memory.size` a constant (FEAT-038, scry#70).** Spends the FEAT-034
premise: a function that touches memory ops no longer collapses to ⊤.

### Changed — FEAT-038 (traces REQ-001, G-005, FEAT-034)

- `memory.size` and `memory.grow` are now modelled in the interpreter instead
  of falling to the unsupported-op fallback, which **scrubbed the whole function
  to ⊤** (every local degraded). Any function reading memory size or growing
  memory now keeps its interval / region / known-bits invariants.
- `memory.size` returns the current size in **pages**; memory never shrinks, so
  it is `[initial, max]` — and the **exact constant `initial`** only when the
  memory is provably fixed: **module-private** (not imported, exported, or
  shared) AND no `memory.grow` in any defined function (scry's own check,
  verify-not-trust). Then only this module's defined code could grow it, which
  the grow-free check rules out — so a fixed-memory module gets `memory.size` as
  a usable constant for bounds-check elision. An **imported** memory uses its
  declared minimum as the sound lower bound (never `[0,0]`); an imported /
  exported / shared memory is never collapsed to a constant (the host or another
  thread may grow it). A **64-bit memory** uses the 2⁴⁸-page ceiling (not the
  memory32 65536) and returns an i64; `memory.size`/`memory.grow` are modelled
  precisely only for the single-memory, memidx-0 case — a multi-memory module
  or a non-zero memidx is ⊤. [four clean-room soundness findings, fixed before
  merge]
- `memory.grow(delta)` evaluates to the sound bounded interval `[-1, max]` (the
  previous size on success, `-1` on failure); it mutates linear memory, not
  locals, so it no longer degrades the function.

### Posture

- Behavioral precision only — no API, WIT, or frozen-JSON-contract change.
- **Falsification statement.** scry claims `memory.size` ∈ `[initial, max]` on
  every run (and `= initial` under verified `bounded_memory`), and
  `memory.grow` ∈ `[-1, max]`. FALSE if memory could exceed `max` pages, or if
  `memory.size` returned a value outside that range, or if `bounded_memory` were
  asserted while a reachable `memory.grow` exists (cross-checked + rejected per
  FEAT-034). Falsifier: a fixture whose concrete `memory.size`/`grow` result
  falls outside the reported interval.

## [2.3.0] — 2026-06-26

Headline: **known-bits × interval-guarded congruence reduced product
(FEAT-037, DD-017, synth#54).** A new abstract domain capturing alignment,
low-bit patterns, and induction strides the interval + octagon domains miss —
for alignment-driven bounds-check elision and bit-level specialization in
codegen consumers.

### Added — FEAT-037 (traces REQ-001, G-005, DD-017)

- New pure crate **`scry-sai-bits`** (`crates/scry-bits`) — the reduced product
  of a known-bits lattice (LLVM-`KnownBits`) and a Granger congruence lattice
  over Wasm's wrapping machine integers, with a `reduce` operator exchanging the
  2-adic residue between them. Zero-dependency `#![no_std]`, the sibling of
  `scry-sai-interval` / `scry-sai-octagon`. Published to crates.io.
- **`AnalysisResult.bit_facts: Vec<BitFact>`** — known-bits / congruence facts
  for locals, produced by an additive straight-line-sound pass over each
  function body (the FEAT-021 "additive pass" precedent: it does not perturb the
  interval/region/octagon/taint fixpoint). Each `BitFact` records, at a
  `local.set`/`local.tee`, the written local's known zeros/ones and congruence
  `(modulus, residue)`. Library-only (not in the WIT mirror or the frozen v1
  JSON contract), like `function_meta` / `param_ranges`.

### Soundness — the wrapping subtlety (DD-017)

- Wasm arithmetic wraps mod `2^w`, and a congruence survives a wrapping
  `add`/`sub`/`mul` only when `m | 2^w`. So a possibly-wrapping transfer weakens
  the modulus to `gcd(m, 2^w) = 2^min(v2(m), w)`; the full modulus is retained
  only when the operand value-range proves the op is wrap-free. This is what
  lets a non-power-of-two stride (`i ≡ 2 (mod 3)`) survive soundly.
- **Mechanized, admit-free** (`proofs/rocq/BitsCongruence.v`, Rocq 9.0.1, all
  theorems "Closed under the global context"): `add_wrap_sound` /
  `sub_wrap_sound` / `mul_wrap_sound` (`(x∘y) mod 2^w ≡ r1∘r2 (mod gcd(m,2^w))`)
  and `add_nowrap_exact` / `mul_nowrap_exact` (full `m` retained under the
  no-wrap guard). The known-bits transfers + the reduction are falsified by the
  crate's exhaustive γ-sweep tests (every residue class mod ≤ 12 × 6 ops at
  `w = 8`, including the wrapping semantics); the bit-vector mechanization is
  named future work, as the octagon DBM transfers were (DD-015 proof-in-slice).

### Posture

- Additive field + new leaf crate (SemVer-minor). The companion bits value is a
  *sound companion* to the interval: where a transfer is unmodelled the result
  is ⊤, which is always sound; the straight-line pass stops at the first
  control-flow op, so every emitted fact was established before any merge.
- **Falsification statement.** scry claims every `BitFact` is a sound
  over-approximation: the local's concrete (post-wrap) value at that pc is
  always in the concretization of the reported known-bits *and* congruence.
  This is FALSE if some modelled transfer (including the wrap-weaken / no-wrap
  retention logic) ever reports a known bit the value violates, or a modulus the
  wrapped value violates. Falsifier: a γ-sweep witness or a `.wat` fixture whose
  concrete result escapes the reported fact.

## [2.2.0] — 2026-06-26

Headline: **interprocedural parameter ranges (FEAT-036, synth#54).** Each
function's parameters now carry the join of the argument values observed across
its call sites — a sound interprocedural fact for downstream specialization.

### Added — FEAT-036 (traces REQ-004)

- `CallEdge.arg_ranges: Vec<AbstractValue>` — the abstract arguments at each
  call site, in parameter order (populated for direct calls; empty for
  `call_indirect` / signature-unknown imports).
- `FunctionSummary.param_ranges: Vec<AbstractValue>` — per parameter, the join
  of `arg_ranges` over every **direct** call site reaching the function. Sound
  by construction: it is `Unknown` (⊤) for every parameter of a function that is
  **exported or the start function** (external entry points whose arguments scry
  cannot bound), and — conservatively — for **every** function in a module that
  bears a **funcref container** (declares/imports any table, or uses any
  `ref.func` in a body, a global init expr, or an element-segment item; see
  soundness note). Otherwise it is the over-approximate incoming value across
  all calls (e.g. a function called with `5` and `10` gets `[5, 10]`), never
  narrower than some reachable call permits.
- Both fields are library-only (read off the `scry-sai-core` `AnalysisResult`);
  the WIT mirror and the frozen v1 JSON contract are unchanged.

### Posture

- Additive fields (SemVer-minor). Sound: the join over all accounted callers is
  an over-approximation; the ⊤ fallback for any unaccounted (external /
  indirect) caller means scry never claims a parameter range that excludes a
  reachable argument.
- **Soundness note (four clean-room findings across three adversarial passes,
  all fixed before merge).** Successive clean-room passes refuted weaker gates.
  (1) An edge-based gate that only ⊤'d functions appearing in a resolved
  indirect-edge target set missed functions reachable through a table whose
  contents scry under-reports (passive/declared element segments, runtime
  `table.init`/`set`, non-constant indices). (2) An *exported funcref table*
  lets the **host** `call_indirect` a defined function even when the module has
  no `call_indirect` of its own. (3) `return_call_indirect` / `call_ref` are
  unsupported ops that scrub to ⊤ and record **no** call-graph edge, so any
  edge-based test misses them. (4) A `ref.func` in a **global init expression**
  (or an element-segment item) takes a defined function's address with **no
  table and no `ref.func` in any function body** — a body-only scan misses it,
  and the resulting funcref escapes through, e.g., an exported global. The root
  cause is uniform: a non-null funcref to a defined function can only originate
  from a `ref.func` (in code *or* a const position) or a table. The final
  **root-cause-sound** rule narrows `param_ranges` *only* when the module has
  **no table (declared or imported), no `ref.func` anywhere (function bodies,
  global init exprs, or element-segment items), and no indirect-dispatch op** —
  in which case no funcref to any defined function can exist anywhere, so no
  indirect or host dispatch is possible and the recorded direct calls are
  provably the complete caller set. A future slice can recover precision in
  funcref-bearing modules with whole-table / escape analysis. Covered by
  `feat036_indirect_call_forces_top`, `feat036_exported_table_forces_top`,
  `feat036_ref_func_forces_top`, and `feat036_global_init_ref_func_forces_top`.

## [2.1.1] — 2026-06-26

### Changed — FEAT-035 (scry#62)

- Bumped `wasmparser` 0.247 → 0.252 across the workspace to dedup the
  dependency tree with downstream consumers (meld/synth) on 0.252. No API
  drift in scry's parse code and no behavioral change to the analysis output —
  the full native suite (interval/region/octagon, provenance, operand-stack,
  reachability, viz) passes unchanged; soundness/MC-DC gates green. Maintenance
  only.

## [2.1.0] — 2026-06-26

Headline: **scry independently verifies the fusion premises and surfaces them
(FEAT-034, scry#5/#51 slice-2).** The premise-consumption follow-on, done the
sound way — *verify, don't trust*.

### Added — FEAT-034 (traces FEAT-032)

- `AnalysisResult.verified_premises: FusionPremises` — scry's OWN determination,
  derived by inspecting the module (independent of any meld-provided premise):
  `bounded_memory` = no `memory.grow` anywhere (linear memory is fixed),
  `closed_world` = no functional imports (no external caller scry cannot see).
  A consumer (synth's footprint proof) can rely on these because scry proved
  them — meld stays out of scry's TCB. Mirrored in the WIT
  (`analysis-result.verified-premises`); surfaced in the scry-viz summary.
- **Cross-check:** when a meld `component-provenance` v3 section asserts
  `bounded_memory = true` on a module that contains `memory.grow`, scry emits an
  `UnsoundnessFallback` diagnostic (a producer↔consumer disagreement detector)
  and keeps its own conservative determination.
- `closed_world` is only conservatively verifiable at the core level (scry
  can't distinguish a cross-component import from a WASI host import), so scry
  never refutes meld's `closed_world`; it reports its own provable value and
  leaves meld's claim surfaced in `provenance.premises`.

### Posture

- Additive field (SemVer-minor). Sound by construction: every `verified_premise`
  is something scry verified itself; the meld premise is only ever a cross-check,
  never a trusted assumption.

### Traceability — FEAT-033 (scry#59): ASPICE V-model verification spine

- Added the Automotive-SPICE v4.0 schema (`aspice`) and a parallel V-model in
  `artifacts/aspice-vmodel.yaml` — stakeholder-req → system-req → sw-req, with
  sys-verification / sw-verification measures that name the **real** evidence
  (native tests, Rocq proofs `proofs/rocq/*.v`, the witness MC/DC gate, host
  tests) discharging each requirement. Closes the "right side of the V": every
  software requirement now has a `verifies` backlink to a verification measure.
  The dev REQ/FEAT/DD roadmap is unchanged (design-intent tracking); the
  sw-reqs are the authoritative verified requirements. Artifacts-only — no code
  or API change.

## [2.0.0] — 2026-06-26

Headline: **`component-provenance` SCPV v3 — the meld→scry boundary reconciled,
plus fusion premises (FEAT-032, scry#63 / meld#313).** First major bump: the
provenance wire format is reshaped, a breaking change to the published
`scry-sai-provenance` / `scry-sai-core` APIs.

### Why a major bump

Investigating scry#63 surfaced that the meld→scry `component-provenance`
boundary had **never connected**: meld emitted JSON v2 (string `component_id`,
`fused_module_sha256`, `code_range`); scry decoded a custom binary `SCPV` v1
(u32 `component_id`) — mutually undecodable, so scry rejected every real meld
section (`BadMagic` → conservative `none`). avrabe ratified **binary-canonical
SCPV v3**: scry's strict `no_std` binary stays the canonical wire shape (keeps
the DO-333 trusted decoder lean — no JSON parser in the trusted base) and grows
meld's richer schema; meld (#313) swaps its section encoder JSON→binary to match.

### Changed — FEAT-032 (REQ-008 / DD-002), **breaking**

- **`scry-sai-provenance`** decodes/encodes `SCPV` **v3**: a fixed header
  carrying the two **fusion premises** meld knows by construction —
  `bounded_memory` (no `memory.grow` → fixed linear memory) and `closed_world`
  (cross-component imports internalised) — plus a `fused_module_sha256`
  binding; per entry a length-prefixed UTF-8 `component_id` (was `u32`) and an
  optional `code_range`. `decode()` now returns a `ProvenanceSection`
  (premises + sha + origins). Strict: hard-errors on bad magic / unknown
  version / malformed flag / bad UTF-8 / truncation / trailing bytes.
- **`scry-sai-core`**: `AnalysisResult.provenance` (`ComponentProvenance`) now
  carries `premises` + `fused_module_sha256`, and `ComponentOrigin` carries the
  string `component_id` + optional `code_range`. Re-exports `FusionPremises` /
  `CodeRange`.
- **WIT** (`component-origin.component-id: string`, new `code-range` +
  `fusion-premises` records, `component-provenance` gains `premises` +
  `fused-module-sha256`) and the JSON-schema contract updated to match.

### Compatibility

- **synth's consumed surface is untouched** — `call_graph`,
  `function_summaries`, `stack_usage`, `reachable_from_exports`, and the
  per-program-point `operand_stack` are unchanged and remain additive-only. The
  break is confined to the provenance types, which synth does not read; so 2.0
  is a smooth bump for synth (heads-up on #51/#54).
- Consuming the premises to *tighten* the analysis (bounded_memory drops
  grow-reachability widening, closed_world tightens reachability) is a separate
  follow-on slice (scry#5 / scry#51); this release lands the format + surfaces
  the premises.

### Falsification statement

If scry decodes a non-v3 (v1/v2) or malformed `component-provenance` payload as
anything other than a hard error (Warning + `provenance = none`) — i.e. a
silent partial parse or a wrong attribution — this release's contract is false.
The `scry-provenance` + `scry-host-tests` round-trip/rejection tests pin it.

## [1.18.0] — 2026-06-23

Headline: **readable demangled names + long-name handling in the dashboard
(FEAT-029)**, plus two follow-ups — **taint/provenance rendering (FEAT-030)**
and a **gated self-analysis robustness check (FEAT-031)**.

### Added — FEAT-029 (REQ-013): demangling + long names

- scry-viz now **demangles** the wasm `name`-section symbols for display:
  Rust legacy (`_ZN…E`) and v0 (`_R…`) via `rustc-demangle` (hash stripped),
  Itanium C++ (`_Z…`) via `cpp_demangle`. A `rust`/`c++` **language tag** is
  shown only when a demangler accepted the symbol; a plain/C name is left
  unchanged and gets no language guess. (scry's own module: `_ZN4core3ptr…
  drop_in_place$LT$…$GT$17h…E` now reads `core::ptr::drop_in_place<…>`.)
- Demangling is deterministic *decoding*, not inference — the **raw symbol is
  always preserved on hover**, so nothing is hidden.
- **Long names** are shortened in place (CSS ellipsis) with the full demangled
  name + raw symbol on the `title` hover; short names are unaffected. The core
  `function_meta.name` stays the raw symbol (presentation-only change).

### Added — FEAT-030 (REQ-013): taint + provenance

- scry-viz renders the two `AnalysisResult` sections it previously dropped,
  **only when present**: taint (noninterference) findings (func:pc · flow kind ·
  High→Low labels · message) and the component-provenance fusion origin map.
  Both faithful, HTML-escaped projections.

### Added — FEAT-031: gated self-analysis robustness check

- A `scry-viz check <module>` subcommand runs structural well-formedness checks
  on the `AnalysisResult` (no inverted `[lo,hi]` interval; 64-hex sha; gapless
  `function_meta`; sorted `reachable_from_exports`) and exits non-zero on a
  violation. Wired into CI (the MC/DC job, on scry's own module) and the
  release publish-pages step — promoting the FEAT-025 dogfood from an artifact
  to a **live gate**. Structural validation (a scry-bug tripwire), not a
  soundness oracle.

### Posture

- All three stay faithful renderings / presentation-only: demangling and the
  taint/provenance sections add no analysis and infer nothing; the check is
  structural. No JavaScript, no external assets (scry-viz invariant intact).

## [1.17.0] — 2026-06-22

Headline: **a call-graph diagram in the dashboard (FEAT-028)** — the FEAT-024
slice-2 visualization, self-contained and zero-JS.

### Added — FEAT-028 (REQ-013)

- `scry-viz` renders the call graph as a **diagram**, two faithful projections
  of the same edges:
  - an **inline SVG** drawn at build time (no JavaScript, no external assets,
    works from `file://`) with a longest-path layered layout (columns
    left→right, cycles bounded), **named nodes** (FEAT-027), import/export node
    styling, and edges styled to match the table's soundness column — direct
    solid, `call_indirect` dashed, unsound-fallback red. Drawn when the graph
    is within a node cap;
  - the **Mermaid `graph LR` source** in a `<details>` block for any size —
    pasteable into GitHub / mermaid.live; the sole diagram above the cap.
- A graph with no resolved edges renders an honest note (e.g. all indirect
  sites unresolved) rather than an empty/broken diagram.

### Posture

- Still a faithful rendering and still self-contained: the diagram draws only
  the analyzer's resolved edges, infers nothing, and adds no JS or external
  asset (consistent with the FEAT-024 / FEAT-026 dashboard).

## [1.16.0] — 2026-06-21

Headline: **human-readable function names + structure in the analysis output
and the dashboard (FEAT-027).** `func 42` becomes `$compute` / `"run"` /
`env.malloc`, and the dashboard groups invariants by function with cross-links.

### Added — FEAT-027 (REQ-013)

- **Core (`scry-sai-core`):** `AnalysisResult.function_meta: Vec<FunctionMeta>`
  — one entry per function index (imports + defined, sorted), each with a
  best-effort `name` (resolved **custom `name` section → export name → import
  `module.field` → `None`**), an `imported` flag, and `exports` names. Parsed
  from the wasm `name` custom section (best-effort; malformed entries skipped)
  plus the import/export sections. A library win for any consumer (synth's
  footprint report reads `$compute`, not `func 42`). Library-only — the WIT
  mirror is unchanged; the wasm wrapper ignores the field.
- **Viz (`scry-sai-viz`):** the Functions table gains **name** + **kind badges**
  (import / `export "run"` / defined) + a per-function **program-point count**;
  rows are anchored. The **call graph** resolves caller/target indices to named
  links (`1 compute → 2 helper`) that jump to the function's row. **Program
  points are grouped into per-function anchored subsections** ("where they
  sit") instead of one flat table. All names are HTML-escaped.

### Posture

- Additive 1.x field (SemVer-compatible). The viz remains a faithful rendering;
  names are a verbatim projection of the `name`/export/import sections, never
  inferred.

## [1.15.0] — 2026-06-21

Headline: **the scry verification dashboard is published to GitHub Pages
(FEAT-026), the same way witness publishes its MC/DC dashboard.** Every release
now deploys a single public dashboard at `https://pulseengine.github.io/scry/`
tying together the two evidence views scry produces.

### Added — FEAT-026 (REQ-013)

- A `publish-pages` job in `release.yml` (on `v*` tag) builds a self-contained
  `dist/` site and deploys it via `actions/upload-pages-artifact` +
  `actions/deploy-pages` (Pages Source = "GitHub Actions"). The site:
  - `index.html` — a landing page (new `scry-viz index` subcommand) linking the
    views that exist;
  - `self-analysis.html` — scry-viz analyzing scry's OWN compiled module
    (`scry_mcdc.wasm`): functions, call graph, diagnostics, and the
    per-program-point invariants incl. the operand stack;
  - `mcdc/` — the witness-viz MC/DC truth-table dashboard over scry's real
    analyzer corpus.
- `scry-viz index --site-dir DIR [--title NAME]` + a `render_index` library
  function (the analogue of `witness-viz pages-index`): emits a self-contained
  landing page linking only the views present on disk, so a partial build still
  yields a valid page. Untrusted fields HTML-escaped.

### Posture

- Pages is a **delivery** surface for the FEAT-024 faithful rendering: it runs
  no new analysis and asserts nothing beyond what the published pages state.
  witness binaries are pinned to the same rev the CI MC/DC gate uses; coverage
  floors are disabled in this job (CI is the enforcing gate — Pages only
  renders).

## [1.14.0] — 2026-06-20

Headline: **scry-viz — a static-HTML visualization of scry's own analysis
output (FEAT-024) — plus a self-analysis dogfood (FEAT-025).** scry already
ships a static-site evidence artifact for MC/DC truth tables (witness-viz);
this release adds the analyzer's own analogue: turn an `AnalysisResult` into a
single self-contained HTML page a human can audit, and run it on scry's *own*
compiled module in CI.

### Added — FEAT-024 (REQ-013)

- New crate **`scry-sai-viz`** (library `scry_viz` + binary `scry-viz`), a
  plain `std` host tool that consumes `scry-sai-core` and renders an
  `AnalysisResult` as a self-contained HTML page — no server, no JavaScript, no
  external assets. Renders: a summary (module SHA-256, schema, worst-case
  shadow-stack bound, counts); a functions table (reachable-from-exports? ·
  recursive? · params · frame · max stack); the call graph (caller · pc ·
  direct/indirect · resolved targets · soundness tag); diagnostics; and the
  per-program-point invariants — `locals` AND the FEAT-023 **operand stack**
  (bottom → top). A singleton interval renders as a bare constant, the full
  domain as `⊤`, an empty operand stack as an explicit `(empty)`.
- `scry-viz <module.wasm|module.wat> [-o out.html] [--title NAME]` CLI.
- Published to crates.io (`cargo install scry-sai-viz`).

### Added — FEAT-025 (dogfood)

- CI step (in the existing MC/DC job) runs `scry-viz` on scry's own compiled
  module (`scry_mcdc.wasm`) and uploads the resulting **`scry-self-analysis`**
  HTML artifact. "scry visualizing scry." This is also a robustness oracle: a
  panic or error analyzing a real, large, compiler-emitted module turns the
  build red, where the tiny hand-written fixtures cannot reach. (Verified
  locally: 548 functions, 423 call edges, 4326 program points, no panic.)

### Soundness

- `scry-viz` is a **faithful rendering**: it re-derives nothing and asserts
  nothing beyond what the `AnalysisResult` already states. Each value shown is a
  verbatim projection of an analyzer field. An empty operand-stack renders as
  `(empty)` — the analyzer's honest "no info here" — never a claim that the
  concrete stack is empty. Attacker-influenced strings (diagnostic messages,
  schema URL, module name) are HTML-escaped.

### Falsification statement

If `scry-viz` displays a value that is NOT a verbatim projection of an
`AnalysisResult` field — i.e. it re-derives, rounds, or over-states any
analyzer output — this release's faithful-rendering claim is false. The native
tests pin the constant-on-stack, empty-stack, and HTML-escaping cases; the
dogfood CI step is the live no-panic oracle on a real module.

## [1.13.0] — 2026-06-20

Headline: **per-program-point abstract operand-stack output (FEAT-023),
driven by the synth collaboration (#54 item 1).** A backend / code-generation
consumer maps Wasm's transient value-stack onto SSA temps / selected
instructions and wants the same constant / range facts scry already proves for
locals. scry's `Interp` already models the operand stack soundly over the
interval domain; this release EXPOSES that state on each program point — no new
analysis. Consumed as the crates.io **library** `scry-sai-core`.

### Added — FEAT-023 (REQ-012)

- `ProgramPoint.operand_stack: Vec<AbstractValue>` — the abstract operand-stack
  at each emitted pc, in stack order (bottom → top). Additive field on a 1.x
  struct (SemVer-compatible, per the field-stability commitment to synth). The
  WIT `program-point` mirror is unchanged this slice (library-only surface).
- fixture-18-operand-stack + native `feat023_operand_stack_constants`: a
  `i32.const 42; i32.const 7; i32.add` sequence yields program points whose
  stack top is the singleton 42 (after the first const) and 49 (after the add),
  with a depth-2 `[42, 7]` stack in between — proving order/depth are preserved.

### Soundness

- Each listed stack slot over-approximates the concrete value at that slot under
  the interval domain (identical to the per-local contract). At a program point
  reached only via write-set havoc (a not-precisely-modelled region), scry emits
  an **empty** operand-stack rather than a stale one — honest silence over a
  false claim. Listing fewer slots than the true height is sound (a vacuous
  claim about the omitted top slots); the only forbidden case is a slot whose
  abstract value does not contain the concrete value.

### Falsification statement

If scry reports an `operand_stack` slot whose interval does NOT contain the
concrete value that Wasm's value-stack holds at that pc in some execution, this
release's soundness claim is false. The native `feat023_operand_stack_constants`
test pins the singleton-constant case; the empty-stack-at-havoc rule is the
conservative guard for the unmodelled case.

## [1.12.0] — 2026-06-20

Headline: **reachable-from-exports output for downstream consumers (FEAT-022
slice-1), driven by the synth collaboration (#51, VCR-MEM-001).** synth needs a
sound call graph + reachability + recursion detection to prove a firmware
shadow-stack / linear-memory footprint fits a RAM budget; the call graph
(FEAT-006) and recursion (FEAT-007/FEAT-021) already shipped, and this adds the
reachability piece — consumed as the crates.io **library** `scry-sai-core`, not
the wasm component.

### Added — FEAT-022 slice-1 (REQ-011 / SCRY-001)

- **`AnalysisResult.reachable_from_exports: Vec<u32>`**: the sorted absolute
  indices of functions reachable (via direct + over-approximated `call_indirect`
  edges) from an exported or start function — a sound **superset** of
  concretely-reachable functions, so a consumer may soundly prune anything
  absent. New export/start-section parsing supplies the BFS roots; the search
  reuses the FEAT-006 static call graph.
- **Soundness contract (REQ-011 / SCRY-001)** formalised for downstream
  consumers: `call-edge.resolved-targets` is a sound superset for `call_indirect`,
  and `function-summary.recursive` is true for any reachable cycle. Mechanized
  superset-soundness in `proofs/rocq/Reachable.v` (`reach_superset`: concrete
  reach ⊆ abstract reach), admit-free.
- **Integration:** synth (a Rust tool) consumes scry as the `scry-sai-core`
  crate — `analyze(module_bytes, config)` returns plain-Rust `call_graph` /
  `function_summaries` / `stack_usage` / `reachable_from_exports`; no wasm
  component, wasmtime, or WIT marshalling. `fixture-17-reachability` + native
  oracle `feat022_reachable_from_exports` (callee included, dead function
  excluded). `SCRY_VERSION` → 1.12.0.

### Changed

- Every crate now has a README (renders on crates.io at this publish).

## [1.11.0] — 2026-06-17

Headline: **the shadow-stack bound is now surfaced in the component's WIT result
AND falsified against real execution (FEAT-021 slice-2).** v1.10 computed the
bound in the native crate; v1.11 exposes it through the shipped `//:scry`
component and adds a live kill-criterion: a self-measuring fixture's true
runtime `__stack_pointer` peak is cross-checked `≤` the reported bound.

### Added — FEAT-021 slice-2b (live kill-criterion)

- **Runtime peak vs. reported bound** (`scry-host-tests`): `fixture-16-stack-
  measured` self-measures its peak — each function records `min(min_sp, sp)`
  (via `select`) into an exported global after lowering the `__stack_pointer`.
  `run_concrete_peak_stack` runs it in core wasmtime and reads
  `sp_init − min_sp`; `fixture_16_runtime_peak_within_bound` asserts the
  component's `max-stack-bytes` (decoded from the composed component) is `≥` that
  measured peak (here `48 ≥ 48`). This makes the FEAT-021 kill-criterion live:
  an analyzer that under-counts a real run fails CI.
- Native oracle `feat021_measured_chain_bound` (the analyzer reports `bytes(48)`
  on the two-mutable-global fixture, resolving SP to global 0). Fixture-16 added
  to the live scry-mcdc corpus (multi-SP-candidate `resolve_sp_global` path).

### Added — FEAT-021 slice-2a (shadow-stack bound surfaced in WIT)

- **`stack-usage` is now part of the analyzer's WIT result** (`scry.wit`): a
  `stack-bound` variant (`bytes(u64)` / `unbounded` / `unknown`), a
  `function-stack` record (per-function frame + subtree max), and a
  `stack-usage` record (`sp-global`, `functions`, `max-stack-bytes`) added to
  `analysis-result`. The component wrapper converts the core `StackUsage` to
  the WIT shape. Additive (no existing field changed); the dynamic-`Val` host
  decoders match fields by name, so prior consumers are unaffected.
- **Host oracle through the composed component** (`scry-host-tests`):
  `fixture_12_stack_bound_via_component` analyzes the chain fixture via the
  *shipped* `//:scry` component and asserts `max-stack-bytes = bytes(56)`;
  `fixture-13` → `unbounded`, `fixture-14` → `unknown`. This proves the bound
  flows end-to-end through the real artifact, not just the native crate.

### Falsification statement

What v1.11 claims: **scry's reported `max-stack-bytes` (read from the shipped
component's WIT result) is `≥` the true peak shadow-stack usage of a real
execution.** Falsifier: `fixture-16-stack-measured` records its actual runtime
`__stack_pointer` peak; if the component's reported bound is ever `<` that
measured peak, CI fails (the analyzer under-counted a real run). Does **not**
claim the bound is tight, nor anything for recursion / dynamic frames / host
stack (reported `unbounded` / `unknown` / out of scope as before). No
version-number behaviour change beyond surfacing the existing bound in WIT;
`SCRY_VERSION` → 1.11.0.

## [1.10.0] — 2026-06-17

Headline: **worst-case shadow-stack bound — the AbsInt StackAnalyzer analogue
for Wasm (FEAT-021 slice-1).** scry now computes a sound over-approximation of
a component's linear-memory shadow-stack usage, reusing the call graph + Tarjan
SCCs it already builds. **This is also the first release to publish the
`scry-sai-*` libraries to crates.io** (the publishing setup below activates on
this `v*` tag).

### Added — FEAT-021 slice-1 (worst-case shadow-stack bound, DD-016)

- **`StackUsage` on the analysis result**: per-function frame sizes + a
  `max_stack_bytes` bound. The shadow stack is the C-style stack Rust/LLVM keep
  in linear memory via the `__stack_pointer` global; each function's frame is
  the constant its prologue (`global.get $sp; i32.const F; i32.sub;
  global.set $sp`) subtracts, and the worst case is the deepest weighted path
  through the call graph — exactly AbsInt StackAnalyzer's value-analysis →
  call-graph → longest-path shape.
- **Reuses the FEAT-006/007 backbone**: a frame-size detector feeds
  `compute_stack_usage`, which folds `frame(f) + max over callees` callees-first
  over the existing Tarjan-SCC reverse-topological order. New global-section
  parsing identifies the mutable-i32 `__stack_pointer`.
- **Soundness guardrails (DD-016), never an under-count**: a recursion SCC →
  `Unbounded` (no finite bound without a ranking function); a dynamic
  `alloca` / unrecognised prologue / ambiguous SP global → `Unknown`; a module
  with no mutable-i32 global → `Bytes(0)` (no shadow stack); host/WASI frames
  out of scope (guest shadow-stack only). `Unbounded`/`Unknown` are never
  treated as zero.
- **Mechanized soundness** (`proofs/rocq/StackBound.v`, `stack_bound_sound`):
  for any active call chain (each step a static callee, each frame ≤ the
  detected size), the frame-sum is ≤ the analyzer's per-function bound — so the
  reported max over all chains over-approximates the true peak under an
  operational push/pop semantics. No admits/axioms; `rocq-proofs` CI job (and
  locally with Coq 9.0.1).
- **Fixtures + oracles**: `fixture-12-stack-chain` (frames 16/32/8 → 56 bytes),
  `fixture-13-stack-recursion` (→ Unbounded), `fixture-14-stack-dynamic`
  (→ Unknown), all in the live scry-mcdc corpus. MC/DC proved **180 → 204**
  (mac local; CI/linux gate). `SCRY_VERSION` → 1.10.0.

### Falsification statement

What v1.10 claims: **for a non-recursive component using the standard
`__stack_pointer` prologue, the reported `max_stack_bytes` ≥ the true peak
shadow-stack usage on every concrete run.** Falsifier: a `.wat` whose true peak
(measured by instrumenting the SP global in wasmtime) exceeds the reported
bound. Does **not** claim: a bound for recursion (reported Unbounded), dynamic
frames (Unknown), or host/WASI stack (out of scope) — slice-2 surfaces the
result in WIT + a host-test oracle; slice-3 adds `call_indirect` target-set
precision. FEAT-021 stays `proposed` until those land.

### Added — crates.io publishing (activates on this tag)

- **The reusable library crates are now publishable to crates.io**, mirroring
  `pulseengine/synth`: a `Publish to crates.io` workflow
  (`.github/workflows/publish-to-crates-io.yml`) fires on every `v*` tag
  alongside `release.yml`, driven by `scripts/publish.rs` — a leaf-first
  dependency-ordered publisher with a 10-attempt / 40s retry loop to ride out
  crates.io index propagation, using the org-wide `CRATES_IO_TOKEN`.
- **Published set** (the genuine reusable work body), under the **`scry-sai-*`
  namespace** (SAI = Sound Abstract Interpretation): `scry-sai-interval`,
  `scry-sai-taint`, `scry-sai-octagon`, `scry-sai-provenance` (leaves) →
  `scry-sai-core`. The crates.io **package** name is `scry-sai-*`; the Rust
  crate (`[lib] name`, e.g. `scry_interval`) and the on-disk directory
  (`crates/scry-interval/`) keep their existing names — the witness DEC-034
  trick — so `use scry_interval` and the Bazel target paths are unchanged.
  Internal path deps now carry `version` so `cargo publish` rewrites them to the
  crates.io coordinate.
- **Wasm-component crates renamed** into the namespace: `wasm-lattice` →
  `scry-sai-lattice`, `scry-analyzer` → `scry-sai-analyzer` (`[package] name`
  only — `[lib] name`, directories, and Bazel targets unchanged). They remain
  `publish = false` and ship as signed `.wasm` release assets: they are `cdylib`
  Wasm components built from Bazel-generated WIT bindings, so a host
  `cargo publish` cannot build them and a `cargo add` consumer cannot use a
  cdylib component (the witness precedent — publish the libraries, ship the
  component). Making them genuine crates.io libraries would require a
  `wit_bindgen::generate!` binding refactor that touches the shipped `//:scry`
  composition for no consumer benefit; deferred. The `scry-host-tests` and
  `scry-mcdc` harnesses remain unpublished.

### Changed

- **`workspace.package.version` aligned to the release-tag line: `0.1.0` →
  `1.9.0`** so the crate version on crates.io matches the `v1.x` release
  artifacts and `SCRY_VERSION`. A future release bump must move the tag, this
  version, and the internal path-dep `version` fields in lockstep (the
  crates.io publish workflow asserts tag == workspace version). The first
  crates.io publish therefore lands on the next release tag.

## [1.9.0] — 2026-06-14

Headline: **the octagon gains Miné strong (tight) closure — pure algebra,
no analyzer output change.** This closes the referenced-paper precision item
AC-011 (FEAT-016 slice-3). Strong closure derives a ±difference bound between
two variables from their unary bounds (`x ≤ 10 ∧ y ≥ 0 ⟹ x − y ≤ 10`) that
plain Floyd–Warshall cannot. FEAT-016's acceptance criterion was already met in
v1.8.0; this is the final precision refinement of the octagon arc.

### Added

- **`scry_octagon::strong_close`** — Floyd–Warshall closure followed by the
  octagon tightening `m[i][j] := min(m[i][j], ⌊(m[i][ī] + m[j̄][j])/2⌋)` and a
  re-close. Sound for integers via the floor (`div_euclid`), matching
  `bound_of`'s projection rounding. `bound_of` now projects through
  `strong_close`.
- **Mechanized soundness** (`proofs/rocq/OctagonStrongClose.v`,
  `strong_close_step_sound`): from `−2·vi ≤ a` and `2·vj ≤ b`, the tightened
  bound `⌊(a+b)/2⌋` over-approximates `vj − vi` — the step drops no concrete
  integer point. No admits/axioms; verified by the `rocq-proofs` CI job (and
  locally with Coq 9.0.1).
- **3 new γ-sweep tests** in scry-octagon: the precision win
  (`strong_close_derives_difference_from_unary_bounds`: derives `x_0 − x_1 ≤ 10`
  from unary where `close` gives INF), concretization-preservation over a grid,
  and bottom-preservation.

### Not changed (honest scope)

- **The analyzer output is identical to v1.8.0.** Strong closure tightens
  difference/sum bounds, never a variable's own unary bound, and the analyzer
  projects the octagon back to **per-variable intervals** (which read unary
  bounds) — so on the current corpus, where the analyzer generates only
  difference + unary constraints, strong vs. plain closure is invisible at the
  output. All fixture invariants (08–11) are byte-identical. `SCRY_VERSION` →
  1.9.0 is a release stamp. The precision becomes observable only when a
  consumer reads the relational (off-diagonal) bounds or the analyzer generates
  sum constraints — future work, not claimed here.

### Falsification statement

What v1.9 claims, made falsifiable: **strong closure is sound (drops no
concrete point) and strictly more precise than Floyd–Warshall on a constraint
system where a difference is implied only by unary bounds.** Falsifier: the
γ-sweep test asserts `strong_close` and the base system admit exactly the same
concrete points (soundness), and `strong_close_derives_difference_from_unary_bounds`
asserts it derives `x_0 − x_1 ≤ 10` where `close` leaves INF (precision); the
Rocq `strong_close_step_sound` independently proves the tightening step. What
v1.9 does **not** claim: any change to the analyzer's interval output (see
above), nor the full integer tight closure's extra unary even-ification.

## [1.8.0] — 2026-06-13

Headline: **the octagon relational product is wired into the analyzer — a loop
counter bounded by a VARIABLE relation (`i < n`, `n` not constant) now stays
bounded.** This is FEAT-016 slice-2b-ii (DD-015), the slice that moves the
FEAT-016 acceptance criterion: a relational constraint between two locals is
preserved across loop iterations instead of being widened away. It builds on
the v1.7 octagon primitives, now carried through the interpreter in lockstep
with the intervals.

### Added / Changed

- **Octagon carried through the structured-CFG interpreter** (`FuncCtx.octagon`,
  dimension = local count). It is joined / widened / **narrowed** in lockstep
  with the interval locals at every merge point — block exit, the loop
  `entry ⊔ back-edges` join, the widening threshold, and (crucially) the
  narrowing phase, because octagon widening drops a slowly-growing difference
  bound (`i − n`) to ⊤ exactly as interval widening drops a counter, and
  narrowing is what re-derives it from the guard. The branch break-state now
  carries the octagon too.
- **Relational guard refinement** (`try_guard_brif_rel`): the idiom
  `local.get A; local.get B; <signed cmp>; br_if D` adds the octagon difference
  constraint the comparison implies on each edge (`A − B ≤ c`) — the
  variable-relation case the v1.6 constant peephole cannot reach.
- **Octagon assignment transfers** (`octagon_transfer` / `classify_store`): a
  `local.set`/`local.tee` is classified by a look-behind over its producer ops
  into `x := c` / `x := y` / `x := y ± c` (the in-place increment `x := x + c`
  uses the v1.7 SHIFT, carrying a relation across the loop body). **The safety
  net: any write the transfer does not model `forget`s that variable's octagon
  relations** — a stale relation is never retained (the soundness rule for the
  whole slice). `br_table` / unsupported ops reset the octagon to ⊤.
- **Reduced product at emission** (`reduce_locals` / `inject_intervals`): inject
  the current interval bounds into the octagon, close, and project each variable
  back as an integer interval, `meet`-ing it with its interval (DD-015 2c
  observability — **no WIT change**). This is where `i ≤ n ∧ n ≤ 10 ⟹ i ≤ 10`.
  The entry octagon of each loop is likewise seeded with the entry interval
  bounds so the relation survives the first `entry ⊔ back-edge` join. A `top`
  octagon (no relations) projects to the identity, so all prior interval-only
  behaviour is preserved exactly.
- **New fixture** `fixture-11-var-bound` (counter bounded by `i < n`, `n` in a
  local) + native oracle `feat016_octagon_var_bounds_counter` (`i` converges to
  `[0,10]`, `hi ≤ 10`, where interval + constant-guard alone give ⊤) + the
  fixture in the live scry-mcdc corpus. MC/DC proved **164 → 180** (mac local;
  CI/linux is the gate), gate floor held at 155 (monotone). `SCRY_VERSION` →
  1.8.0.

### Soundness evidence

The integration composes pieces proven / falsified in isolation, applied at the
established merge points: the octagon transfers (`forget`, assign, the
increment shift) are γ-sweep-falsified in `scry-octagon` (v1.7); the
octagon→interval projection rounding is mechanized in
`proofs/rocq/OctagonProject.v` (`proj_interval_sound`, v1.7); the loop
fixpoint's post-fixpoint soundness is the generic `LoopFixpoint.v`
(`loop_postfixpoint_sound`, v1.5) instantiated at the octagon transfer; and
injecting true interval bounds only tightens. The integration-level gate is the
native + host soundness oracle over the whole fixture corpus (abstract ⊒
concrete), plus the forget-on-unmodelled-write safety net.

### Falsification statement

What v1.8 claims, made falsifiable: **a loop counter bounded by a variable
relation `i < n` converges to a finite interval, soundly.** Falsifier:
`fixture-11-var-bound` counts `i` up while `i < n` with `n = 10` held in a
local; if the analyzer reports `i` as ⊤ after the loop (the interval/const-guard
behaviour, since the guard compares two locals), or if the concrete result `10`
falls outside `i`'s interval, the claim is false (the native + host soundness
oracles check `hi ≤ 10` and `10 ∈ [lo,hi]`). What v1.8 does **not** claim:
Miné strong/tight closure (the extra octagon precision of AC-011) — that is the
remaining slice-3; and relations more complex than a single difference against
a guarded counter may still widen.

## [1.7.0] — 2026-06-13

Headline: **the octagon relational domain grows the primitives the analyzer
needs — pure algebra, no analyzer behavior change yet.** This is the
smallest-sound-first prerequisite for FEAT-016 slice-2b-ii (DD-015): the
relational loop fixpoint that will let a counter bounded by a *variable*
relation (`i < n`, `n` not constant) stay bounded — the case guard refinement
(v1.6, constant guards only) cannot reach. v1.7 lands and proves the octagon
operations in isolation; v1.8 wires them into the interpreter.

### Added

- **Analyzer-facing octagon primitives** (`crates/scry-octagon`), all
  coherence-maintaining (they set both a DBM cell and its `m[i][j] = m[j̄][ī]`
  twin, so `close` can propagate a difference bound + a unary bound into a
  tighter unary bound — the relational product's whole point):
  - `add_diff` / `set_upper` / `set_lower` — coherent difference and unary
    constraints.
  - `forget(k)` — the sound havoc transfer for a write of an unknown value to
    local `k` (close, then clear `x_k`'s rows/cols; constraints among the other
    variables are preserved).
  - `assign_const` / `assign_copy` / `assign_add_const` — the transfer
    functions for `local.set` of a const / a copy / `x := y + c`. The in-place
    increment `x_k := x_k + c` (the loop-counter case) does **not** forget — it
    SHIFTS every bound touching `x_k`, which is exactly what carries a
    relational bound like `x_k − x_n ≤ −1` across the increment (→ `≤ 0`).
  - `bound_of(k)` — project the closed octagon onto variable `x_k` as an
    integer interval, halving the doubled DBM bounds with floor/ceil rounding;
    `None` iff infeasible.
  - `narrow` — octagon narrowing, recovering bounds widening discarded.
- **Mechanized projection soundness** (`proofs/rocq/OctagonProject.v`,
  `proj_interval_sound`): reading `2·x ≤ U` back as `x ≤ ⌊U/2⌋` (and the lower
  dual) over-approximates the variable's true range — the soundness link the
  v1.8 octagon→interval fold will rely on. No admits/axioms; verified by the
  `rocq-proofs` CI job (and locally with Coq 9.0.1).
- **9 new γ-sweep tests** in scry-octagon falsifying every primitive against
  the concrete octagon semantics on a grid of points (the crate's established
  evidence kind), including the two that pin the relational mechanism:
  `coherent_diff_plus_unary_projects_to_tighter_unary` (`i ≤ n−1 ∧ n ≤ 10 ⟹
  i ≤ 9`) and `increment_shifts_relations_not_forgets`.

### Not changed

- **The analyzer output is identical to v1.6.0.** The octagon is not yet
  carried through the interpreter — `SCRY_VERSION` → 1.7.0 is a release stamp,
  not a behavior change. FEAT-016 remains `proposed`; the interpreter
  integration (fixture: a variable-bounded loop counter) is v1.8.0.

### Falsification statement

What v1.7 claims, made falsifiable: **the octagon primitives are sound — each
transfer over-approximates the concrete semantics, and projecting a bound to an
integer interval drops no concrete value.** Falsifier: the γ-sweep tests check
each primitive against `gamma` (the concrete DBM semantics) on a grid; if any
transfer admits fewer points than the concrete operation produces — e.g. if the
increment shift dropped the `x_k − x_n` relation, or `bound_of` rounded the
wrong way — a sweep assertion fails. The Rocq `proj_interval_sound` independently
proves the projection rounding. What v1.7 does **not** claim: any analyzer-
visible precision improvement — that is v1.8, when the octagon is integrated.

## [1.6.0] — 2026-06-05

Headline: **guard refinement — a loop counter bounded by its own exit test now
converges to a finite interval instead of ⊤.** v1.5 (slice-2a) gave loops a
real interval fixpoint, but a counter `i` bounded only by the exit test
`i < C` still widened to ⊤ because the interval domain could not read the
guard. v1.6 (FEAT-016 slice-2b-i, DD-015) lets the analyzer refine a local's
interval by the half-space implied by a signed `local <cmp> const` guard, then
**narrows** the over-widened header back down — the first step of the
relational track.

### Added / Changed

- **Guard refinement (FEAT-016 slice-2b-i).** A peephole (`try_guard_brif`)
  recognises the `local.get L; i32.const C; i32.<cmp>; br_if D` idiom (and the
  3-op `local.get L; i32.eqz; br_if D` form). On the **taken** edge it meets
  `L` with the guard's half-space (recorded to the branch target); on the
  **not-taken** edge it meets `L` with the complement (`refine_interval`). Only
  **signed** comparisons are refined — unsigned wrap semantics would make the
  signed half-space unsound, so they are deliberately left unrefined.
- **Interval narrowing at loop headers.** `loop_region` gains a narrowing phase
  after widening: it re-applies the body and replaces the header's infinite
  bounds with the recomputed finite ones, descending to a tighter sound
  post-fixpoint. A guard-bounded counter now converges to `[0,10]` where
  slice-2a widened it to ⊤.
- **Fixpoint state-leak fix.** The widening/narrowing passes re-run the loop
  body many times with deliberately-coarse (often ⊤) intermediate headers;
  their `br`-to-outer-label states are now snapshotted and restored so only the
  converged header contributes to the enclosing block's exit join. Without this
  the post-loop value stayed ⊤ (the stale ⊤-era taken edge poisoned the join).
- **Mechanized soundness, in-slice** (`proofs/rocq/GuardRefine.v`,
  `refine_sound`): meeting an interval with a guard's half-space never drops a
  concrete value that satisfies the guard, so the refined per-edge invariant
  over-approximates the states flowing down that edge. No admits/axioms;
  verified by the `rocq-proofs` CI job (and locally with Coq 9.0.1).
- **MC/DC proved rose 155 → 164** (macOS local; canonical x86_64-linux CI is
  the gate) with the new `fixture-10-guard-bound` in the live gate driving the
  guard-refinement / narrowing decisions. Gate floor raised 148 → 155 proved
  (still below the new value, monotone since added fixtures only add coverage);
  `full` stays floored at 3 (platform-sensitive). New native oracle
  `feat016_guard_bounds_counter` (counter converges to `[0,10]`, `hi ≤ 10`).
  `SCRY_VERSION` → 1.6.0.

### Known limitations

- **Constant guards only** (slice-2b-i). A counter bounded by a *variable*
  relation (`i < n`, `n` not constant) still widens to ⊤ — preserving such
  inter-variable constraints across iterations is the **octagon relational
  product** of slice-2b-ii, with Miné closure as slice-3 (DD-015). FEAT-016
  remains `proposed`.

### Falsification statement

What v1.6 claims, made falsifiable: **a loop counter bounded by a constant in
its own signed exit guard converges to a finite interval, soundly.** Falsifier:
`fixture-10-guard-bound` counts `i` up while `i < 10`; if the analyzer reports
`i` as ⊤ after the loop (the slice-2a behaviour), or if the concrete result
`10` falls outside `i`'s interval, the claim is false (the native + host
soundness oracles check exactly this — `hi ≤ 10` and `10 ∈ [lo,hi]`). What v1.6
does **not** claim: precision on variable-bounded counters, or refinement of
unsigned comparisons — both still widen until slice-2b-ii.

## [1.5.0] — 2026-06-04

Headline: **a real loop fixpoint — loop-carried values now converge instead
of being discarded.** v1.4 made loops sound by write-set havoc (widen every
written local to ⊤). v1.5 (FEAT-016 slice-2a, DD-015) replaces that with a
sound iterate-then-widen abstract interpreter, so a local written in a loop
keeps the precise interval it converges to.

### Added / Changed

- **Structured-CFG interval fixpoint (FEAT-016 slice-2a).** `run_function_body`
  becomes a recursive interpreter with **break-state accumulation** — the
  correct Wasm structured dataflow: `br`/`br_if` record the current locals
  into the targeted label; a `block`'s exit is the fall-through joined with
  its break states; a `loop` iterates `header = entry ⊔ back-edges`, widening
  after the threshold to a post-fixpoint (terminating via scry-interval's
  ascending-chain `widen`). `if` / `br_table` / non-empty block types keep
  the sound v1.4 havoc/scrub fallback. A loop-written local now converges
  (e.g. `[0,7]`) where v1.4 gave ⊤.
- **i32 comparison family lifted** (`eqz`/`eq`/`ne`/`lt`/`gt`/`le`/`ge` →
  the bounded `[0,1]`, no local scrub). Loop exit tests use these; under the
  v0.2 catch-all they scrubbed every local, which silently degraded loops
  (so v1.4's loop precision was partly masked — now genuinely exercised).
- **Mechanized soundness, in-slice** (`proofs/rocq/LoopFixpoint.v`,
  `loop_postfixpoint_sound`): a post-fixpoint of a sound transfer, covering
  the entry, over-approximates every concrete loop iterate. No admits/axioms;
  verified by the `rocq-proofs` CI job.
- **MC/DC proved rose 131 → 155** with the new `fixture-09-loop-converge` in
  the live gate (full-MC/DC = 4 on the canonical x86_64-linux CI build; it is
  5 on macOS — that metric is platform-sensitive, so the gate floors `proved`
  primarily). Floor calibrated to CI at 148 proved / 3 full. New native
  oracles for fixture-08
  (loop-invariant survives, now via the real fixpoint) and fixture-09
  (loop-written local converges to a bounded interval). `SCRY_VERSION` → 1.5.0.

### Known limitations

- **Interval-only** (slice-2a of FEAT-016). A loop *counter* like `i` (bounded
  only by the relation `i < n`) still widens to ⊤ — the **octagon relational
  product** that preserves such constraints across iterations is slice-2b
  (DD-015), with Miné closure as slice-3. FEAT-016 remains `proposed`.

### Falsification statement

What v1.5 claims, made falsifiable: **a local written to a constant inside a
loop converges to a bounded interval, soundly.** Falsifier:
`fixture-09-loop-converge` writes `m=7` each iteration; if the analyzer
reports `m` as ⊤ after the loop (the v1.4 havoc behaviour), or if the
concrete result (`0` or `7`) falls outside `m`'s interval, the claim is false
(the native + host soundness oracles check exactly this). What v1.5 does
**not** claim: precision on relationally-bounded loop counters — those still
widen until slice-2b.

## [1.4.0] — 2026-06-04

Headline: **the analyzer models loops.** Through v1.3 the interval pass
scrubbed every local to ⊤ on any control flow (`block` / `loop` / `if` hit
the v0.2 `UnsoundnessFallback`). v1.4 lands the first slice of FEAT-016
(DD-014): a sound structured-control model by **write-set havoc** — the
beginning of the 2.0 capability track and the prerequisite for the octagon
relational product (FEAT-016 slice-2).

### Added / Changed

- **Structured-control interval fixpoint via write-set havoc (FEAT-016
  slice-1).** `run_function_body` now intercepts `block` / `loop` / `if`
  regions (empty block type): it widens to ⊤ exactly the locals the region
  writes (`local.set` / `local.tee` — the only operators that write a Wasm
  local, so the static `region_write_set` scan is complete) and **preserves
  every other local's precise pre-region interval**, then continues analysis
  past the region. Non-empty block types and already-degraded state keep the
  sound v0.2 scrub fallback; `if` pops its condition operand. Loop-invariant
  locals now survive loops instead of being lost.
- **Mechanized soundness, in-slice (`proofs/rocq/WriteSetHavoc.v`).**
  `havoc_sound`: the havocked abstract post-state over-approximates every
  concrete post-state that writes only the region's write set (so: any number
  of loop iterations). No admits, no axioms; verified by the `rocq-proofs`
  CI job.
- **MC/DC coverage rose** (the new control-flow decisions, exercised by the
  new `fixture-08-counted-loop` in the live gate): proved conditions
  **119 → 131**, full-MC/DC decisions **4 → 5**. The `mcdc` gate floor is
  raised to 125 / 5 to lock in the gain (DD-013).
- New oracles: native `feat016_loop_invariant_local_survives` (drives
  `analyze()` directly) and the end-to-end host test
  `fixture_08_loop_invariant_survives`. `SCRY_VERSION` → 1.4.0.

### Known limitations

- This is slice-1 of FEAT-016: loop-**written** locals widen to ⊤ (no
  loop-carried precision yet); the relational octagon product that keeps
  `i < len` / `base+off` constraints across iterations is slice-2 (tracked in
  DD-014). FEAT-016 is therefore not yet complete.

### Falsification statement

What v1.4 claims, made falsifiable: **a loop-invariant local survives a loop
with its precise interval, soundly.** Falsifier: `fixture-08-counted-loop`'s
`k` is set to 42 before the loop and never written inside it; if the
analyzer reports `k` as ⊤ (or omits it) after the loop, or if the concrete
`counted(n) = 42` ever falls outside `k`'s abstract interval, the claim is
false (the native + host soundness tests check exactly this). What v1.4 does
**not** claim: precision on loop-**written** locals — those soundly widen.

## [1.3.1] — 2026-06-03

Headline: **MC/DC is now a live CI gate with a published truth-table
visualisation.** v1.2 landed the witness MC/DC measurement over the real
analyzer core but ran it as a release-time evidence step; v1.3.1 rolls it
into the test suite (DD-013) so it runs on every change and a coverage
regression turns the build red — REQ-010 becomes a live oracle, not a
one-shot artifact. The shipped analyzer artifact is behaviour-identical
(this is CI/tooling/evidence only; `SCRY_VERSION` → 1.3.1 to track the tag).

### Added

- **`crates/scry-mcdc/mcdc-gate.sh` + the `mcdc` CI job.** Builds the harness
  to `wasm32-wasip1`, runs `witness instrument / run --invoke-all / report`
  over the real analyzer decisions, and **fails the build** if
  `conditions_proved` (< 110) or `decisions_full_mcdc` (< 4) regress — read
  from `report.json`, not stdout. CI provisions `witness` + `witness-viz`
  pinned to a witness commit (so the floor stays meaningful across witness
  upgrades) and caches the built binaries.
- **Static truth-table visualisation (`witness-viz export`).** The same job
  turns the report into a static HTML site — an overview page plus one page
  per decision and per gap row, each rendering the truth table — uploaded as
  the `scry-mcdc-viz` CI artifact and GitHub-Pages-deployable. The witness
  philosophy ("the truth table is the artifact, not the percentage") made
  inspectable. Aggregate counts are written to `evidence/viz-summary.json`.

### Falsification statement

What v1.3.1 claims, made falsifiable: **the MC/DC measurement is a gate, not
a snapshot — a code change that drops a proved condition fails CI.**
Falsifier: on a branch, weaken the analyzer so a transfer-function condition
no longer proves, push, and observe the `mcdc` job stay green; if it does,
the gate is not live. What it does **not** claim: that the residual gaps
(v1.2) are closed — the floor (110/4) sits below the full condition count by
design, gating against *regression* while the named gaps remain open.

## [1.3.0] — 2026-06-02

Headline: **the abstract-vs-concrete soundness oracle is now live, with no
skip.** Through v1.2 `scry-host-tests/tests/soundness.rs` ran the analyzer
behind a `skip_if_wac_limitation` fallback — the composed `//:scry` couldn't
load in wasmtime (the wac/wasmtime-45 root-import limitation), so the
abstract side silently degraded to a concrete-only check that could not
catch an unsound analyzer. FEAT-013 (v1.1) made the analyzer self-contained;
v1.3 removes the skip and makes the oracle total and non-vacuous.

### Changed

- **No skip (FEAT-015 / reviewer finding #3).** Deleted the dead
  `skip_if_wac_limitation` / `is_wac_import_dependencies_limitation` helpers.
  `fixture_01/02/05` now call `run_analyzer(...)?` and `composed_component_-
  loads` calls `Component::from_file(...)?` — every test **hard-fails** on an
  analyzer error. The abstract-vs-concrete soundness assertion runs on every
  CI invocation; there is no path that quietly downgrades to concrete-only.

### Added

- **`fixture-07-bounded-local` — a non-vacuous soundness oracle (FEAT-015 /
  reviewer finding #4).** `fixture-02`'s only checkable local is a parameter
  initialised to `⊤`, so "concrete ∈ ⊤" is trivially true and can never
  falsify an unsound analyzer. The new fixture sets a declared local to a
  constant, so the analyzer infers a **bounded** interval (`[100, 100]`,
  confirmed live). The harness asserts the interval is **not `⊤`** *and*
  contains the concrete return value (`100`), so a buggy analyzer (dropped
  `local.set`, or a wrong bound) would be caught.

### Falsification statement

What v1.3 claims, made falsifiable: **the shipped analyzer is run live on
every fixture and every observed concrete value lies inside the analyzer's
abstract result — including a bounded (non-`⊤`) interval.** Falsifier: run
`cargo test -p scry-host-tests --test soundness` against the shipped
component (`SCRY_COMPONENT_PATH` or `bazel build //:scry`); if any fixture's
abstract side is skipped, or `fixture-07`'s local 0 is `⊤`, or any concrete
value falls outside its abstract interval, the claim is false. The oracle no
longer has a skip path, so "green" now means "ran and held," not "didn't
run."

## [1.2.0] — 2026-05-31

Headline: **the analyzer's real decisions now carry MC/DC coverage
evidence.** v1.2 closes the witness step of the original feature loop,
blocked since v0.1 by the composition gap (v1.1 made `analyze()` runnable;
v1.2 makes it *instrumentable*). Per DD-012, the analyzer's decision logic
is extracted into a pure, bindgen-free core so witness can reconstruct an
MC/DC truth table over the **real** transfer functions driven by the
**real** corpus — not a synthetic proxy.

### Added / Changed

- **`crates/scry-analyze-core` (FEAT-014 / DD-012).** The analyzer's full
  pipeline — wasmparser parse, the interval + region-memory fixpoint, the
  call-graph / SCC / summary machinery, and the taint (noninterference)
  walk, with ~40 helpers — moves out of `scry-analyzer` into a pure
  `#![no_std]` crate with plain-Rust result types mirroring the WIT. Same
  dual-compile pattern as scry-interval: it builds natively, to
  `wasm32-unknown-unknown` (witness instruments it), and into the shipped
  `wasm32-wasip2` component. The soundness-critical transfer functions now
  run on pure types with no per-op WIT marshalling.
- **`scry-analyzer` is now a thin canonical-ABI wrapper.** It keeps only
  `struct Component`, the `Guest` impl, the field-by-field WIT⇄core
  conversions (pure boilerplate, no analysis), and the `export!` macro;
  `analyze()` delegates to `scry_analyze_core::analyze`. Its deps slim to
  `scry-analyze-core`. `bazel build //:scry` and the host-test soundness
  oracles stay green — the move is behaviour-identical.
- **`crates/scry-mcdc` — witness MC/DC over the real analyzer.** A harness
  whose 16 no-arg `run_*` exports drive `analyze()` over the corpus
  fixtures (5 fixtures × config variants: taint on/off, diagnostics on/off,
  widening 1 vs 3, plus an overflow fixture). `witness run --invoke-all`
  accumulates per-branch counters across all executions so MC/DC
  independence pairs exist. witness reconstructs **662 source-level
  decisions** and proves **119 conditions under MC/DC** (4 full-MC/DC),
  including conditions in the soundness-critical interval transfer
  functions — versus **0** proved by the discarded synthetic-domain spike.
- **`#[inline(never)]` on the scry-interval transfer functions** (per
  DD-012) so each keeps a standalone DWARF decision cluster for witness's
  reconstruction. The MC/DC predicate body (`witness-mcdc/v3`) is produced
  by `witness predicate --kind mcdc` for sigil to sign at release; the
  truth table was committed at `crates/scry-mcdc/evidence/report.json`; since
  scry#235 only the release asset `scry-<v>-mcdc-evidence.tar.gz` counts.

### Known limitations

- MC/DC coverage is **partial-with-named-gaps**, not zero-gap. Some
  transfer-fn straddle→TOP decisions remain `no_witness`/`gap` (a witness
  multi-instance-attribution effect); each residual gap is named with its
  closing approach in `crates/scry-mcdc/README.md` (FEAT-014 AC#1's
  name-the-gap escape hatch). REQ-010 thus has initial structural-coverage
  evidence; full closure is tracked for v1.2.x.

### Falsification statement

What v1.2 claims, made falsifiable: **the witness MC/DC pipeline runs over
the analyzer's real decision logic and proves conditions inside the shipped
soundness-critical transfer functions.** Falsifier: rebuild
`crates/scry-mcdc` to `wasm32-wasip1` and run `witness instrument → run
--invoke-all → report --format mcdc-json`; if `report.json` does not show
proved (`full_mcdc`) conditions attributed to the interval transfer
functions' source lines, the claim is false. What v1.2 does **not** claim:
zero unresolved gap rows — the residual safety-relevant gaps are named, not
proved closed.

## [1.1.0] — 2026-05-30

Headline: **the shipped artifact is finally the real one.** v1.1 closes
the composition gap recorded as the v1.0.1 open finding (FEAT-013 /
DD-011): through v1.0 the composed `//:scry` was a ~4.6 KB hollow shell —
wac's `--import-dependencies` left both sub-components as root-level
component imports, which wasmtime 45 rejects, so `analyze()` could never
run and analyzer source never reached the shipped binary. v1.1 makes the
analyzer self-contained and executable.

### Added / Changed

- **`crates/scry-interval`** — new pure, zero-dep crate holding the
  interval + region-memory algebra, extracted from `wasm-lattice`
  (byte-identical transfer functions; soundness mechanized in
  `proofs/rocq/Soundness.v` + `Region.v`). Same dual-compile pattern as
  scry-octagon / scry-taint / scry-provenance.
- **Self-contained analyzer (FEAT-013 / DD-011).** The analyzer now links
  the interval/region (scry-interval), taint (scry-taint), and octagon
  (scry-octagon) algebra as Rust crate deps via a thin local `domain`
  module, instead of importing `pulseengine:wasm-lattice/domain` over WIT.
  The `scry` world drops the cross-component import (the `interval` record
  is declared locally), so the analyzer component imports only WASI and
  runs standalone. The wasm-lattice component still exports the same
  `domain` interface (DD-008 dogfood), now off the analyzer's execution
  path. `SCRY_VERSION` → 1.1.0.
- **`//:scry` is the analyzer component itself, not a `wac_compose`.** The
  actual mechanism that closes the gap: `wac compose` (as the
  `wac_compose` rule invokes it, with `--import-dependencies`) emits a
  component that *imports* `pulseengine:scry` at the root rather than
  embedding it — the hollow 2,669-byte shell wasmtime rejects. Since the
  analyzer is now self-contained, `//:scry` is a `genrule` that copies the
  public `scry_analyzer_component` alias (a multi-megabyte component with
  the analyzer embedded — ~3.17 MB on the verifying build, vs the prior
  2,669-byte hollow shell) to the stable `scry.wasm` name release.yml and
  the host harness read. 0 non-WASI imports, `wasm-tools validate` ok; the
  authoritative artifact digest ships in the release's `SHA256SUMS`. The
  genrule copies the macro's public `scry_analyzer_component` alias, not
  the private `_release` sub-target (a cross-package reference to the
  private target was the visibility error that broke an earlier cut).
- **Live runnable gate (`feat013_live_analyze_gate`).** A no-skip host
  test that loads the shipped component and invokes the live `analyze()`
  on a real module — the process exits non-zero if it cannot run. Prior
  to v1.1 it would have failed on the wasmtime root-level-import
  rejection; it now passes (6 program points on fixture-01).
- **Host-test config marshalling fixed.** `run_analyzer`'s dynamic
  `analysis-config` record sent only 2 fields; `analysis-config` has
  carried 3 since v0.8 (FEAT-009's `taint-policy`), so wasmtime rejected
  the call with "expected 3 fields, got 2". This was invisible until v1.1
  because the component never instantiated, so the call path was always
  skipped. With it fixed, the abstract-vs-concrete soundness oracle in
  `fixture_02` runs for the first time and passes — every concrete input
  lies in the reported abstract interval, with the unwritten param held
  at top.

### Falsifiable kill-criterion

Two binary properties, both now true (were both false through v1.0.1):
1. **AC#1** — a source edit to the analyzer changes the composed
   artifact's SHA-256 (the version bump moved it off the frozen
   `30f8d4e2…` hash that was identical across v0.9–v1.0.1).
2. **AC#2** — the live `analyze()` runs in wasmtime 45 on the shipped
   `//:scry` (`feat013_live_analyze_gate`, no skip path, exit 0).
If either regresses, the gap has reopened.


## [1.0.1] — 2026-05-30

### Fixed

- **`SCRY_VERSION` self-report corrected to the shipped version.** The
  `analyze()` diagnostic banner ("scry &lt;version&gt; — wasm-lattice
  cross-component import alive") hard-codes `SCRY_VERSION`, which was left
  at `"0.9.0"` when v1.0.0 shipped (the version-bump edit did not land in
  the v1.0.0 PR). The constant feeds only an `Info`-level diagnostic
  string — no soundness, invariant, or analysis behaviour was affected,
  and the v1.0.0 artifact is otherwise correct — but a v1.0.0 component
  that self-reports `0.9.0` is the kind of provenance mismatch scry
  exists to catch, so it is corrected here to `"1.0.1"`.

### Falsifiable kill-criterion

`grep 'SCRY_VERSION: &str = "1.0.1"' crates/scry-analyzer/src/lib.rs`
matches, and the released artifact's `analyze()` diagnostic reports the
same version string as the release tag. If the constant and the tag ever
disagree again, this release is wrong.

## [1.0.0] — 2026-05-29

Headline: **the safety goal closes**. v1.0 is the capstone: the mechanized
soundness proof now covers the full shipped v0.1–v0.4 domain stack, and
the six-domain credit dossier assembles the per-standard evidence map
that closes the top-level safety goal [[G-001]] — all three DO-333
technique classes (abstract interpretation, deductive proof, model
checking) are staffed with runnable, version-pinned, and now
mechanically-proven evidence. This is the "AI writes the code; here is
the proof it's sound" thesis made concrete.

### Added

- **Full-stack mechanized soundness** ([[FEAT-011]] AC#1). The Rocq
  proof extends from the v0.9 interval theorem to the whole shipped
  stack, each with **no admits and no axioms** (verified by
  `bazel test //proofs/rocq:...`):
  - `proofs/rocq/Region.v` — region-offset soundness and bounds-check-
    elision soundness (`in_bounds_sound`: a proven-in-bounds offset
    interval means every concrete access is in range — the loom
    REQ-004 use case), plus distinct-region non-aliasing.
  - `proofs/rocq/CallGraph.v` — the resolved `call_indirect` target set
    always contains the concrete target (`callgraph_resolution_sound`),
    reducing call-graph soundness to interval-index soundness; constant
    indices resolve precisely; disjoint indices are provably unreachable.
  - `proofs/rocq/Reachability.v` — the reachability lattice algebra
    (`Reachable` is the sound top; join over-approximates; partial
    order). Honest scope: lattice-proven, not yet analyzer-consumed.
- **Six-domain credit dossier** ([[FEAT-011]] AC#3) —
  `docs/credit-dossier-v1.md` ([[DOC-CREDIT-DOSSIER-V1]]). A
  REQ-001..008 → evidence map (mechanized / runnable / contract / paper)
  and a per-standard credit cross-walk for the abstract-interpretation
  technique class across DO-178C/DO-333, ISO 26262-6, IEC 61508,
  IEC 62304, EN 50128, and ECSS. Ships inside the cosign-signed release
  compliance bundle (REQ-005).
- **Safety-case closure.** New evidence nodes `Sn-005` (dossier →
  [[G-001]]) and `Sn-006` (mechanized stack → [[G-002]]); the G-002
  soundness evidence is upgraded from asserted/placeholder to
  mechanized. `SCRY_VERSION` → 1.0.0.

### Known limitations (deferred to v1.1+)

- **SpecTec→interval-transfer soundness-by-construction backend**
  ([[FEAT-011]] AC#2) — the one research-grade leg with real unknowns —
  is deferred to v1.1 rather than risk it blocking the milestone.
- The mechanized **interval `add`** models the no-wrap integer core; the
  shipped `i32_add` widens to ⊤ on possible 2³² wrap (trivially sound,
  `γ(⊤)=ℤ`). The WasmCert-Coq-backed wrap-aware proof is the named
  [[TE-004]] future slice.
- **Reachability** is lattice-proven but not yet consumed by analyzer
  code (deferred when the v0.4 call-graph slice shipped); the dossier
  credits the lattice algebra, not a shipped reachability transfer.
- Tool qualification (DO-330 / ISO 26262-8 §11) is out of scope.

### Falsifiable kill-criterion

The full v0.1–v0.4 domain-stack soundness proof builds with **no admits
and no axioms** — `bazel test //proofs/rocq:soundness_test
//proofs/rocq:region_test //proofs/rocq:callgraph_test
//proofs/rocq:reachability_test` all PASS. If any γ-soundness theorem
fails to close, the proof build goes red and v1.0's central claim — that
the shipped abstract domains over-approximate the concrete Wasm
semantics — is falsified.

## [0.9.0] — 2026-05-29

Headline: **relational reasoning + the first mechanized soundness proof**.
Two legs of [[FEAT-010]] land together: the octagon relational abstract
domain ([[AC-011]], Miné) and the first Rocq theorem proving scry's
interval transfer functions are *sound* — they over-approximate the
concrete integer semantics ([[AC-003]] / [[AC-001]]). Where the v0.2
`Lattice.v` proved only the order laws, v0.9 proves the Galois
soundness, including `add_sound` — the soundness of the interval `add`
the analyzer reduces `i32.add`/`i64.add` to.

### Added

- **Octagon relational domain** ([[FEAT-010]], [[AC-011]]). New pure,
  zero-dependency crate `crates/scry-octagon`: the standard
  Difference-Bound-Matrix encoding of `±x±y ≤ c` constraints —
  `top`/`bottom`/`is-bottom`, Floyd–Warshall `close`, `leq`/`join`
  (pointwise max of closed DBMs, over-approximating the union)/`meet`
  (pointwise min, exact intersection)/`widen` (keep-stable-drop-growing,
  for fixpoint termination)/`add-bound`. Like `scry-taint` /
  `scry-provenance`, the same source compiles to `wasm32-wasip2` (where
  `wasm-lattice`'s new WIT `octagon` record + `octagon-*` ops delegate to
  it — [[DD-008]] dogfood, so shipped == falsified code) and natively
  (where the host harness checks the lattice laws AND concretization
  soundness). The octagon crosses the WIT boundary as `(dim, list<s64>)`
  because the DBM is variable-length. Composes with the interval/region/
  taint domains rather than replacing them.
- **Mechanized interval-domain soundness** ([[FEAT-010]] AC#2,
  [[AC-003]]). `proofs/rocq/Soundness.v` proves, in Rocq with **no
  admits and no axioms**, that the interval transfer functions
  over-approximate the concrete integer semantics via a concretization
  `γ`: `γ(⊥)=∅`, constant soundness, `⊑`→γ-inclusion (the Galois
  order), `join` over-approximates the union, `meet` = intersection, and
  `add_sound` (`za∈γ(a) → zb∈γ(b) → za+zb ∈ γ(a⊞b)`). Extends the v0.2
  Rocq scaffold ([[FEAT-012]]). Verified by
  `bazel test //proofs/rocq:soundness_test` (9 theorems, 9 `Qed`, 0
  admits).
- **AADL `data Octagon`** in `spar/scry.aadl` (the relational domain on
  the lattice surface, mirroring `Interval`/`MemoryRegion`); rivet
  FEAT-010 flipped to `draft` with the narrow v0.9 scope; new
  `docs/octagon-and-soundness-v1.md` ([[DOC-OCTAGON-SOUNDNESS-V1]]);
  roadmap capability ladder extended.

### Known limitations (deferred to a later FEAT-010 slice)

- The analyzer's **loop-carried relational fixpoint** (maintaining an
  octagon over local pairs across loop iterations — AC#1's "across loop
  iterations"). v0.9 ships the domain + WIT dogfood + native
  falsification; wiring the relational fixpoint into the analyzer's
  two-phase walk is next (mirrors how FEAT-008 shipped the contract
  before the live `analyze()` path).
- Miné's **strong/tight closure** (a precision, not soundness,
  refinement).
- Importing the **WasmCert-Coq** `i32` module ([[TE-004]]) as the
  concrete model to mechanize the wrap-aware bounded `i32.add` transfer.
  `Soundness.v` proves the unbounded/no-wrap core; the shipped `i32_add`
  widens to `⊤` on possible wrap, which is trivially sound (`γ(⊤)=ℤ`).
- As with FEAT-008, the live `analyze()` round-trip stays gated by the
  wac_compose / wasmtime-45 limitation, so the octagon algebra is
  falsified natively (`crates/scry-octagon` +
  `crates/scry-host-tests/tests/octagon.rs`).

### Falsifiable kill-criterion

Two, both mechanical and CI-gated:
1. **Octagon soundness:** closure preserves the concretization γ, `join`
   over-approximates the union, `meet` is exactly the intersection, and
   `add-bound` encodes the intended difference constraint — checked
   against an independently-recomputed γ over dense concrete sweeps in
   `crates/scry-octagon` and `crates/scry-host-tests/tests/octagon.rs`.
   If any op drops a concrete point, the build goes red.
2. **Interval soundness:** `proofs/rocq/Soundness.v` builds with no
   admits and no axioms (`bazel test //proofs/rocq:soundness_test`). If
   any γ-soundness theorem fails to close, the proof build goes red.

## [0.8.0] — 2026-05-29

### Added

- **Taint / noninterference domain (FEAT-009, AC-007 — Wanilla-class).**
  A two-point security-label lattice `low ⊑ high` lifted pointwise over
  values and the control-context, giving a sound *termination-insensitive
  noninterference* analysis that composes with (does not replace) the
  interval and region domains.
  - **`scry-taint` crate.** A new pure, zero-dependency crate holding the
    label-lattice algebra (`bottom`/`top`/`leq`/`join`/`meet`). Like
    `scry-provenance`, it compiles to both `wasm32-wasip2` (where
    `wasm-lattice`'s WIT `label-*` exports delegate to it, so the shipped
    lattice code is exactly the falsified code) and natively (where the
    host harness checks the lattice laws).
  - **`wasm-lattice` label domain.** The `pulseengine:wasm-lattice/domain`
    interface gains `label` + `label-bottom`/`label-top`/`label-leq`/
    `label-join`/`label-meet`, dogfooded across the WIT boundary (DD-008)
    like the interval/region ops.
  - **Analyzer taint pass.** Opt-in via `analysis-config.taint-policy`
    (declared High `high-params` sources / Low `low-results` sinks). A
    dedicated shadow-taint walk propagates labels through the operand
    stack and locals and — unlike the interval pass, which scrubs on
    control flow — interprets structured `if`/`else`/`block`/`end` to
    raise a control-context label, capturing the *implicit* flows that
    distinguish noninterference from mere explicit-flow taint. A
    noninterference finding is emitted when a declared Low result carries
    the High label at exit, surfaced on the new additive
    `analysis-result.taint-findings` field (and an additive
    `taint-findings` block in the v1 invariant contract). Any unmodelled
    operator (`loop`, `br*`, value-typed blocks, `call*`, memory/global
    ops) conservatively raises the taint state to High — sound: it can
    only add taint, never miss a flow.
- AADL (`SecurityLabel` / `TaintPolicy` / `TaintFindings` data + ports),
  rivet FEAT-009 flipped to `draft` with the narrow v0.8 scope, and the
  capability ladder updated (`docs/roadmap.md`,
  `docs/taint-noninterference-v1.md`).

### Known limitations (deferred to a later FEAT-009 slice)

- Tainted store/load tracking through linear memory (memory as a sink),
  multi-principal / lattice-of-sets labels, value-sensitive
  declassification, unstructured-control implicit flows (`loop` taint
  fixpoint, `br_table` post-dominator analysis), and the Wanilla
  shared-benchmark differential corpus (AC#2).
- As with FEAT-008, the live `analyze()` round-trip stays gated by the
  wac_compose / wasmtime-45 root-import limitation, so the lattice and
  finding shapes are falsified natively (`crates/scry-taint` +
  `crates/scry-host-tests/tests/taint.rs` + `tests/contract.rs`), not via
  a live component call.

### Falsifiable kill-criterion

- The security-label lattice obeys its algebraic laws AND forward
  propagation never moves *down* the lattice (`join` is an upper bound;
  `high` is absorbing) — so a Low result is provably independent of every
  High source and "absence of a finding implies noninterference" is
  sound. Checked exhaustively over the (height-1) lattice in
  `crates/scry-taint` (12 tests) and `crates/scry-host-tests/tests/taint.rs`
  (6 tests); the `taint-finding` contract shape is pinned in
  `tests/contract.rs`. If any law fails, the build goes red.

## [0.7.0] — 2026-05-29

Headline: **the meld→scry typed boundary**. scry can now decode the
`component-provenance` custom section meld emits into a fused module and
*project* every analyzed fused-module function index back to the
component + function it was lowered from. This is the provenance-first
slice of [[FEAT-002]] (Component-Model AI), realizing the option-(b)
decision locked in [[DD-002]]: meld owns Core Wasm fusion correctness,
scry owns Component-Model semantics, and the custom section is the typed
contract between them.

### Added

- **`crates/scry-provenance`** — a pure, zero-dependency crate ([[FEAT-002]],
  [[DD-002]]) defining the `component-provenance` section's binary format
  (`SCPV` v1: magic + version + little-endian function-origin entries),
  a strict `decode`, an `encode`, and the `project()` lookup. The *same
  source* compiles into the `wasm32-wasip2` scry-analyzer component
  (`#![no_std]` + `alloc`) and natively into the host harness, so the
  contract is mechanically falsifiable on the cargo path. Carries inline
  round-trip / strict-rejection / projection unit tests.
- **Analyzer provenance pre-pass + projection** (`crates/scry-analyzer`).
  The pre-pass decodes a `component-provenance` custom section via
  `scry_provenance::decode` (a malformed section is a `Warning` + `none`,
  never a partial parse); after the analysis phases, every analyzed fused
  function is projected to its component origin via
  `scry_provenance::project` and surfaced as a per-function diagnostic.
- **WIT + contract additions** (additive, backward-compatible).
  `analysis-result` gains `provenance: option<component-provenance>`
  (records `component-provenance` / `component-origin`); the v1 JSON
  contract (`contracts/scry-invariants-v1.schema.json`) gains an optional
  `provenance` object — a v0.6 document with no `provenance` key still
  validates.
- **`docs/component-provenance-v1.md`** (`DOC-COMPONENT-PROVENANCE-V1`) —
  the section's binary format, the meld⇄scry data flow (mermaid), and how
  scry consumes it. `docs/invariant-schema-v1.md` extended with the
  provenance field mapping.
- **Native provenance test** (`crates/scry-host-tests/tests/provenance.rs`)
  — exercises the boundary crate end-to-end, including round-tripping the
  payload through a *real Wasm custom section* parsed back with the exact
  `wasmparser` API the analyzer uses. The contract test gains a
  `provenance_is_optional_and_tight` case. CI grows
  `cargo clippy/test --package scry-provenance`.

### Known limitations / deferred

- **The meld-side section emitter is a separate cross-repo concern**
  (the producer half), mirroring the [[FEAT-008]] / meld#192 pattern.
  v0.7.0 ships scry's half: the format, the strict decoder, and the
  projection primitive.
- **Handle-state analysis is a later FEAT-002 slice.** The resource
  handle lattice (fresh/owned/borrowed/dropped) + use-after-drop
  detection (AC#1), host-call may-reach effect sets (AC#3), and WIT
  refinement-predicate discharge (AC#4) are deferred.
- **Projection validated against constructed origin tables**, not a live
  `analyze()` call — the abstract-side host harness stays skipped on the
  `wac_compose` root-import / wasmtime-45 limitation. The decode/project
  mapping is well-defined and tested; live end-to-end projection lights
  up when that limitation lifts.
- `Verus Formal Proofs` CI job still informational.

### Falsifiable kill-criterion for v0.7.0

This release is wrong if a function-origin table that meld could
legitimately emit fails to survive `decode(encode(x)) == x` lossless
round-trip, or if `project()` ever mis-attributes a fused-module
function index to the wrong component origin — or invents an origin for
an unmapped index. The `crates/scry-provenance` unit tests and
`crates/scry-host-tests/tests/provenance.rs` are the live falsifiers:
they assert lossless round-trip (including through a real Wasm custom
section), exact attribution, `None` for unmapped indices, and strict
rejection of every malformed payload shape (bad magic, unknown version,
truncation, trailing garbage).

## [0.6.0] — 2026-05-28

Headline: **the analyzer→optimizer contract**. scry's invariant
output is now a stable, versioned JSON-schema contract that loom (or
any consumer) can validate against without coupling to scry's WIT
types. Five releases of *proving* things — intervals, regions, call
graphs, summaries — become a machine-consumable artifact another
tool can act on ([[FEAT-008]], satisfies [[REQ-004]]).

### Added

- **Versioned invariant JSON-schema contract** ([[FEAT-008]], #19).
  `contracts/scry-invariants-v1.schema.json` — JSON Schema draft
  2020-12, `$id https://pulseengine.eu/scry-invariants/v1`,
  `additionalProperties: false` throughout, faithful to the WIT
  `analysis-result`. This is the URL the `invariant-bundle.schema`
  field has carried since v0.1; v0.6.0 formally defines it.
- **`docs/invariant-schema-v1.md`** (`DOC-INVARIANT-SCHEMA-V1`) —
  the field-by-field WIT→JSON mapping, a mermaid scry→loom data-flow
  diagram, a worked `fixture-01-constant-fold` example, and the
  rationale tying each invariant kind to the loom transform it
  unlocks:
  - **singleton interval** (`lo == hi`) on an instruction result →
    loom can **constant-fold** to `i32.const lo`.
  - **in-region load** (region-pointer offset proven within
    `memory.size`) → loom can **elide the bounds check**.
  - **singleton call-edge target set** → loom can **devirtualize**
    `call_indirect` to a direct `call`.
- **Native contract test** (`crates/scry-host-tests/tests/contract.rs`)
  — builds a representative `analysis-result` value, serializes it
  via `serde_json`, validates against the schema with `jsonschema`,
  and asserts 7 malformed instances are rejected. Runs in CI's Test
  job (pure native serde+jsonschema; independent of the skipped
  component-loading path).

### Known limitations / deferred

- **Loom-side consumption is a separate cross-repo issue** (filed
  against `pulseengine/loom`, the FEAT-002/meld#192 pattern). v0.6.0
  is scry's half of the contract: publish + validate the schema.
  loom ingesting it to drive transforms + Z3 translation-validation
  is loom's half.
- **Contract validated against a hand-built `analysis-result`**, not
  a live `analyze()` call — the abstract-side host harness stays
  skipped on the `wac_compose` root-import / wasmtime-45 limitation.
  The serialization mapping is well-defined and tested; live
  end-to-end serialization lights up when that limitation lifts.
- `Verus Formal Proofs` CI job still informational.

### Falsifiable kill-criterion for v0.6.0

This release is wrong if a representative `analysis-result` value —
one the analyzer could legitimately emit — serializes to JSON that
*fails* validation against `contracts/scry-invariants-v1.schema.json`,
or if a structurally-malformed bundle *passes* it. The
`crates/scry-host-tests/tests/contract.rs` suite is the live
falsifier: it asserts both directions (valid bundle accepted, 7
malformed bundles rejected).

## [0.5.0] — 2026-05-28

Headline: **interprocedural precision**. scry no longer throws away
information at function-call boundaries. Per-function abstract
summaries, computed bottom-up over the sound call graph from
FEAT-006, let a call return a precise interval instead of `top`
([[FEAT-007]], [[AC-010]] Stiévenart & De Roover SCAM 2020). The
demonstrable win: `main()` calling `add_one(41)` now infers
`{42, 42}` where v0.4.0 yielded `top`.

### Added

- **Compositional summary-based interprocedural analysis**
  ([[FEAT-007]], #17). Two-phase: phase 1 computes a per-function
  summary in reverse-topological order over the call-graph SCC
  condensation (an iterative `#![no_std]`-safe Tarjan — callees
  before callers); phase 2 is the existing per-function fixpoint,
  but each call site applies the callee's summary instead of
  pushing `top`. For small (≤64 op) non-recursive direct callees
  with concrete arguments, scry re-evaluates the callee with the
  actual argument intervals (context-sensitive precision). New
  `function-summary` record + `function-summaries` field on
  `analysis-result` in the WIT; `FunctionSummary` data type +
  `summaries_out` port in the AADL model. New fixture
  `fixture-05-interproc.wat` (precise `add_one(41) = {42,42}` plus
  a recursive function whose summary is soundly `top`).
  - Soundness: `summary_f(args)` over-approximates
    `{ f(c) : c ∈ γ(args) }` because it is the intraprocedural
    fixpoint (sound per [[FEAT-001]] AC#1) run with params bound to
    `args`, with widening at recursion frontiers guaranteeing a
    sound post-fixpoint. Applying it at a call site is sound because
    the call-site arguments are themselves sound abstractions.
    Reduces to interval-domain soundness + the sound call graph.
  - Termination: functions in a non-trivial call-graph SCC use the
    context-insensitive `top`-summary and are never re-evaluated;
    re-eval is bounded by `REEVAL_MAX_DEPTH=8` and
    `REEVAL_MAX_OPS=64` backstops. Provably terminating regardless
    of SCC-detection correctness — worst case falls back to `top`.

### Known limitations / deferred

- **Context-insensitive for recursive / large / indirect callees.**
  Functions in an SCC, beyond the 64-op threshold, or reached only
  through `call_indirect` use the sound `top`-summary. Full
  polyvariant context-sensitivity and re-eval through
  `call_indirect` are future work.
- **No cross-component summaries.** Summaries are computed within a
  single fused module; cross-component summary reuse pairs with the
  meld `component-provenance` story ([[DD-002]], meld#192) and is
  deferred.
- **The ≥50k-instruction / ≥60%-precise benchmark milestone** (the
  [[AC-010]] corpus target) is not yet measured — needs a benchmark
  harness over real fused PulseEngine modules.
- Abstract-side host-harness assertion still skipped (wac-compose /
  wasmtime-45 limitation, unchanged); concrete oracle runs.
- `Verus Formal Proofs` CI job still informational.

### Falsifiable kill-criterion for v0.5.0

This release is wrong if, for any function `f` and concrete inputs
`c`, scry's computed summary excludes the value `f(c)` actually
produces — i.e. if an interprocedural result *under*-approximates.
The `scry-host-tests` concrete oracle on `fixture-05` runs
`main()` under wasmtime, observes `42`, and asserts `42` is within
scry's interprocedurally-inferred `{42,42}` — exact match, so both
soundness and the precision claim are checked in one shot.

## [0.4.0] — 2026-05-28

Headline: **sound call graphs**. `call_indirect` — the dominant
source of unsoundness across Wasm static analyzers ([[MF-003]], 83%
of real Wasm uses it) — is now resolved soundly. scry intersects
the operand-stack index interval with the function-table bounds and
resolves the exact target set, dispatching through the same interval
domain whose soundness FEAT-001 AC#1 established ([[FEAT-006]],
[[AC-008]] Paccamiccio et al. 2024).

### Added

- **Sound `call_indirect` resolution** ([[FEAT-006]], #15). The
  analyzer parses the table + active element segments in a pre-pass,
  then on `call_indirect` clamps the top-of-stack index interval to
  `[0, table_len)` and resolves the target set from the element
  segments. A **constant index resolves to exactly one target**
  (precise); an unconstrained index resolves to the whole table
  (sound over-approximation, `Warning`-tagged). Both are tagged
  `sound` — scry never produces the unsound *under*-approximation
  that plagues other Wasm analyzers per [[MF-003]]. Direct `call`
  also records a (trivially sound) single-target edge. `analysis-result`
  gains a `call-graph: list<call-edge>` field; new `soundness-tag`
  enum and `call-edge` record in the WIT. `CallIndirect` no longer
  emits `UnsoundnessFallback`.
  - Soundness argument: for any concrete execution reaching a
    `call_indirect` with concrete index `k`, `k ∈ [lo,hi]` (the
    interval is sound per [[FEAT-001]] AC#1), so the resolved target
    set `{ table[j] : j ∈ [lo,hi] ∩ [0,table_len) }` includes
    `table[k]`. Soundness reduces to interval-domain soundness.
  - New fixture `fixture-04-call-indirect.wat`: a 3-entry funcref
    table with a constant-index call (precise `{1}`) and an
    unconstrained-param call (whole-table `{0,1,2}`).
- **`CallEdge` / `CallGraph` in the AADL model** (`spar/scry.aadl`)
  + a `callgraph_out` port wired through the analyzer process.

### Known limitations / deferred

- **No interprocedural value propagation.** FEAT-006 resolves the
  call *graph*, not call *effects*: after a call, params are popped
  and `top` is pushed per result (sound, pessimistic). Interprocedural
  fixpoint via compositional summaries is [[FEAT-007]] (v0.5).
- **Passive/declared element segments and non-constant active
  offsets** resolve to whole-table over-approximation (sound,
  imprecise). Constant active-offset segments are precise.
- Abstract-side host-harness assertion still skipped (the v0.3
  wac-compose/wasmtime-45 limitation, unchanged); the concrete-side
  oracle continues to run.
- `Verus Formal Proofs` CI job still informational (upstream
  `rules_verus` sysroot issue).

### Falsifiable kill-criterion for v0.4.0

This release is wrong if there exists a concrete execution that
reaches a `call_indirect` and dispatches to a function NOT in the
target set scry resolved for that call site — i.e. if scry ever
*under*-approximates a call graph. The soundness reduction above
makes this checkable: any counterexample would also be a
counterexample to the interval domain's soundness on the index
operand, which `scry-host-tests` exercises.

## [0.3.0] — 2026-05-28

Headline: **memory bounds + a mechanical soundness harness**. The
analyzer gains a region-based linear-memory abstract domain so the
canonical base+offset memory-access pattern is proven in-bounds
instead of falling back to `top` ([[FEAT-005]]). A new host
wasmtime test crate runs the composed component and checks the
analyzer's invariants against concrete execution, turning the
v0.2.0 kill-criterion from hand-checkable into CI-gated
([[FEAT-001]] AC#3).

### Added

- **Region-based linear-memory domain** ([[FEAT-005]], #12).
  `wasm-lattice` gains a `region` abstract type — `(region-id: u32,
  offset: interval)` — plus `region-create` / `region-offset` /
  `region-leq` / `region-join` / `region-meet` / `region-widen`
  transfer ops, all exported over the `pulseengine:wasm-lattice/domain`
  WIT interface ([[DD-004]]). The analyzer recognises the canonical
  `i32.const base; i32.const off; i32.add; i32.load` pattern,
  tags the result as a region-pointer, and emits a precise `Info`
  ("bounds-check elision safe") or `Warning` ("cannot prove
  in-region") diagnostic in place of v0.2's blanket
  `UnsoundnessFallback`. Region transfer ops dispatch through the
  imported lattice interface, preserving the [[DD-008]] dogfood.
  New fixture `fixture-03-region-bounds.wat` pins the canonical
  case (`[104, 108)` access in the 64 KB default region). Loaded
  *values* still widen to `top` at v0.3 — per-region content
  tracking is v0.4+ territory ([[FEAT-007]]).
- **Host wasmtime test harness** ([[FEAT-001]] AC#3, #13). New
  native cargo crate `crates/scry-host-tests/` (wasmtime 45 +
  wasmtime-wasi + wat). Three integration tests run each WAT
  fixture as a core Wasm module under wasmtime, capture the
  concrete return value, and assert it lies within the abstract
  interval scry reports — the v0.2.0 kill-criterion made
  mechanical. `compute() = 84 ∈ {84,84}` (exact), `doit(x) = x+5 ∈
  Top` across five inputs. Promotes the CI `Clippy` and `Test`
  jobs from no-op placeholders to real `cargo clippy` + `cargo
  test` runs; the `Test` job bazel-builds the composed component
  first, then runs the harness.

### Changed

- **CI `Clippy` and `Test` jobs are now real** (#13). No longer
  placeholders — `Clippy` runs `cargo clippy --package
  scry-host-tests -- -D warnings`; `Test` runs `bazel build //:scry`
  then `cargo test --package scry-host-tests`.

### Known limitations / deferred

- **Abstract-side soundness assertion is currently skipped in the
  harness.** `rules_wasm_component`'s `wac_compose` passes
  `--import-dependencies` to wac, which encodes each dependent
  package as a root-level component import on the composed
  `scry.wasm`. wasmtime 45 rejects root-level component imports, so
  the harness's in-process call to `analyzer.analyze` falls back to
  a `::notice::` skip. The **concrete-side oracle still runs** (each
  fixture executed under wasmtime, return value captured). The full
  abstract-vs-concrete assertion lights up automatically when any of:
  (a) wasmtime supports root-level component imports, (b)
  `wac_compose` stops passing `--import-dependencies`, or (c) scry
  adds a host re-compose step. Tracked as a follow-up.
- **Loaded memory values still widen to `top`** ([[FEAT-005]]
  precision deferred to [[FEAT-007]]); single default region per
  module; `memory.grow`/`memory.size` still hit the v0.2 fallback.
- **No sound `call_indirect`** — [[FEAT-006]], the v0.4.0 milestone.
- **`Verus Formal Proofs` CI job** still informational (upstream
  `rules_verus` sysroot issue, unchanged from v0.2).

### Falsifiable kill-criterion for v0.3.0

This release is wrong if `cargo test --package scry-host-tests`
passes while the analyzer reports an abstract interval that
*excludes* the concrete value a fixture actually computes. The
harness's concrete-side oracle is the live falsifier:
`fixture_01_constant_fold` and `fixture_02_param_plus_const` both
run the fixture under wasmtime and assert containment. (When the
abstract-side skip is lifted per the limitation above, the
falsifier becomes total rather than concrete-only.)

## [0.2.1] — 2026-05-27

Headline: **compliance bundle ships, finally**. Patch release fixing
the v0.2.0 release-tail gap that left the `compliance-evidence.tar.gz`
asset off the GitHub Release. No analyzer or toolchain changes.

### Fixed

- **`release.yml` compliance step** (#11, closes #10): bumped the
  `pulseengine/rivet/.github/actions/compliance@v0.6.0` invocation's
  `rivet-version` input from `v0.3.0` to `v0.13.1`. v0.3.0 was too
  old to parse scry's `schemas/research-ext.yaml` local schema
  extension, so the action's internal `rivet validate` failed with
  37 errors and no archive was emitted on the v0.2.0 release run.
  Also dropped the unrecognised `single-page` and
  `include-data-formats` inputs that produced warnings on the same
  call (they don't exist in the action's v0.6.0 schema; valid
  inputs are `report-label`, `homepage`, `other-versions`, `theme`,
  `offline`, `rivet-version`, `output`, `archive`, `archive-name`,
  `project-dir`).

### Falsifiable kill-criterion for v0.2.1

This release is wrong if the GitHub Release for v0.2.1 does NOT
include an asset matching `scry-0.2.1-compliance-evidence.tar.gz`
with a valid cosign signature. v0.2.0's release shipped 13 assets
without the bundle; v0.2.1 must ship 16 (the bundle + its `.sig` +
its `.pem`).

## [0.2.0] — 2026-05-27

Headline: **real analysis ships**. The v0.1.0 scaffold's hardcoded
invariant bundle is replaced by a working interval-domain
abstract-interpretation fixpoint over Wasm Core Model arithmetic,
running through the `pulseengine:wasm-lattice/domain` cross-component
import on every transfer ([[FEAT-001]] acceptance criterion #1). The
PulseEngine proof toolchain (`rules_verus` + `rules_rocq_rust`) is
wired into the Bazel build, with one provable theorem per family on
the lattice algebra ([[FEAT-012]]). Releases now ship rivet
compliance evidence as a cosign-signed asset, and PRs touching the
artifact graph get a sticky `rivet-delta` comment so reviewers can
see what changed without diffing YAML.

### Added

- **Real interval-domain fixpoint** ([[FEAT-001]] AC#1, #8).
  `crates/scry-analyzer/src/lib.rs` rewritten: parses the input Wasm
  module with `wasmparser`, walks straight-line arithmetic in each
  function, maintains an abstract operand stack and per-local
  abstract state, and emits a `ProgramPoint` snapshot per
  instruction. Every interval transfer (`I32Const`, `I32Add`,
  `I32Sub`, `I32Mul`, `LocalGet`/`Set`/`Tee`) dispatches through
  the imported `pulseengine:wasm-lattice/domain` interface,
  preserving the [[DD-008]] dogfood on every call. `module_sha256`
  populated via `sha2`. Unsupported ops (control flow, memory,
  calls, refs, GC, SIMD) emit `DiagnosticSeverity::UnsoundnessFallback`
  and widen the locals to `domain::top()` — soundness over
  precision ([[REQ-001]]). Test fixtures under
  `crates/scry-analyzer/test-fixtures/` document expected
  invariants for two arithmetic-only Wasm modules.
- **Verus + Rocq proof toolchain wired into Bazel** ([[FEAT-012]],
  #7). `MODULE.bazel` pulls `rules_verus@a49f72ef` and
  `rules_rocq_rust@090b875c` (synth-canonical pins) plus
  `rules_nixpkgs_core@0.13.0` for the hermetic Rocq build. New
  `proofs/verus/` contains a Verus theorem on `join` commutativity;
  new `proofs/rocq/` contains a Rocq theorem on interval-lattice
  ⊑-reflexivity discharged by `lia`. New CI jobs
  `Rocq Formal Proofs` (PASS) and `Verus Formal Proofs`
  (informational at v0.2 — upstream `rules_verus` sysroot bug
  documented inline, doesn't block the merge). Mechanized
  soundness proof of the interval domain against WasmCert-Coq
  remains deferred to [[FEAT-010]] in v0.9.
- **Rivet compliance evidence in releases** (v0.2-prep, #6).
  `release.yml` invokes the canonical
  `pulseengine/rivet/.github/actions/compliance@v0.6.0` composite
  action (same one sigil and spar use) and tarballs the result as
  `scry-<version>-compliance-evidence.tar.gz`. v0.2.0 is the first
  release to ship the bundle; cosign signs it alongside the other
  release assets.
- **`rivet-delta` PR check** (v0.2-prep, #6). Sticky comment on every
  PR touching `artifacts/`, `schemas/`, `spar/`, or `rivet.yaml`.
  Reports `rivet validate` head-vs-base, the artifact-count delta,
  full `rivet diff`, and `spar parse` result. Pattern adapted from
  rivet's own `rivet-delta.yml`. Informational only.
- **`README.md`** updated post-v0.1.0 (#4).

### Changed

- **`actions/checkout` upgraded from `@v4` to `@v6`** across both
  workflows (v0.2-prep, #6). Removes the Node.js 20 deprecation
  warning for the one action where Node 24 support exists today.
  Other Node 20 actions (`actions/cache`, `Swatinem/rust-cache`,
  `sigstore/cosign-installer`, `bazelbuild/setup-bazelisk`,
  `actions/attest-build-provenance`, `peter-evans/*`) have no
  Node 24-compatible release yet; warnings remain for those until
  upstream ships.
- **CI workflow gains a Nix install step on the Bazel-build job**
  (#7). Adding `register_toolchains("@rocq_toolchains//:all")` in
  `MODULE.bazel` forces nix-build resolution for every `bazel
  build`, not just the proofs targets. The install step makes the
  main composed-component build green again. Matches the synth
  `ci.yml` pattern.
- **`crates/scry-analyzer/Cargo.toml`** adds `wasmparser = "0.247"`
  and `sha2 = "0.10"` workspace deps (#8). Both with
  `default-features = false` for `#![no_std]`.

### Known limitations / deferred

- **No host wasmtime test harness** — [[FEAT-001]] acceptance
  criterion #3, still pending. The Wasm fixtures in
  `crates/scry-analyzer/test-fixtures/` document expected invariants
  but aren't yet executed against the analyzer in CI. Promoting
  the placeholder `Clippy` + `Test` CI jobs to real `cargo` runs
  lands with this.
- **No region-based memory model** — [[FEAT-005]]; the analyzer
  emits `UnsoundnessFallback` on the first memory op.
- **No control flow** — `if`/`loop`/`br_if` etc. emit
  `UnsoundnessFallback` and widen the function's locals to
  `domain::top()`. Widening for loops is a v0.3+ concern.
- **No sound `call_indirect`** — [[FEAT-006]] in v0.3.
- **`Verus Formal Proofs` CI job fails** — informational only;
  `librustc_driver-*.so` shared-library issue inside
  `rules_verus@a49f72ef`. The same pin works for synth; reason
  is under investigation. The Rocq proof path is fully green and
  is the more important leg for the FEAT-010 mechanized soundness
  roadmap.

### Falsifiable kill-criterion for v0.2.0

This release is wrong if, on any well-formed Wasm Core Model module
whose execution scry-analyzer's `analyze` interprets to completion
without emitting an `UnsoundnessFallback` diagnostic, the returned
`invariant_bundle.points` contains *any* `ProgramPoint` whose
abstract local state excludes a value that the program actually
computes for some concrete input. The forthcoming host wasmtime
harness ([[FEAT-001]] AC#3) will be the mechanical falsifier — until
it lands, the fixtures in `crates/scry-analyzer/test-fixtures/`
document the expected invariants for two arithmetic-only modules
and a careful reader can hand-check them against the JSON
`analysis-result` the analyzer emits.

## [0.1.0] — 2026-05-27

Headline: **scaffolding ships**. The full PulseEngine Wasm-component toolchain
proven end-to-end on scry's own build (the dogfood gate for `DD-008`).
No real abstract-interpretation logic yet — that lands with `FEAT-001`
acceptance criterion #1 in the v0.2 cycle. v0.1.0 ships the *structure*
so every subsequent change has typed traceability, CI gates, signed
release evidence, and a green Bazel build to anchor on.

### Architecture and source code

- **AADL architecture model** at `spar/scry.aadl` modelling the two-process
  composition (`LatticeProcess` + `AnalyzerProcess`). Validates with
  `spar parse`.
- **WIT interface definitions** per crate:
  - `crates/wasm-lattice/wit/wasm-lattice.wit` exports the
    `pulseengine:wasm-lattice/domain` interface (interval domain ops +
    i32 transfer functions).
  - `crates/scry-analyzer/wit/scry.wit` imports the lattice domain and
    exports the `pulseengine:scry/analyzer` interface.
- **Two wasm32-wasip2 component crates** under `crates/`:
  - `wasm-lattice` — interval-domain library, `#![no_std]`. Implements
    bottom / top / leq / join / meet / widen / constant-i32 / i32-add /
    i32-sub / i32-mul.
  - `scry-analyzer` — analyzer scaffold that exercises the
    cross-component lattice import end-to-end via
    `domain::constant_i32(42)` as the dogfood gate.
- **Bazel build via `rules_wasm_component` v1.0.0** (pinned to commit
  `d2347fbf` via `git_override` since v1.0.0 is not yet in BCR).
  `bazel build //:scry` produces a valid wasm32-wasip2 Component Model
  artifact at `bazel-bin/scry.wasm` via `wac_compose` and
  `composition.wac`.
- **Cargo workspace** with `[workspace.package]` single source of truth
  for `version` / `edition` / `license` / `repository` / `authors`.
  Both member crates inherit via `.workspace = true`. Rust edition
  pinned to **2024**.

### Rivet artifact graph

- **64 typed artifacts** across 11 types (academic-reference,
  technology-evaluation, market-finding, requirement, feature,
  design-decision, safety-goal, safety-strategy, safety-solution,
  safety-context, safety-justification). `rivet validate` PASS, 0
  warnings.
- **Local schema extension** at `schemas/research-ext.yaml` adding
  three cross-artifact link types: `references-paper`,
  `addresses-finding`, `evaluates-tech`.
- **Three new design decisions** added during the v0.1 cycle:
  - DD-008: scry ships as a Wasm Component Model component (dogfood).
  - DD-009: build with Bazel + `rules_wasm_component`.
  - DD-010: hand-write WIT to match the AADL model for v0.1;
    integrate spar-codegen in a later version.
- **DD-002 closed** in favour of option (b) — meld emits a minimal
  `component-provenance` custom section; scry analyzes original
  component sources upstream of meld. Cross-repo dependency tracked at
  `pulseengine/meld#192`.
- **FEAT-012 added** as a v0.2 proposed feature: wire `rules_verus` +
  `rules_rocq_rust` into the Bazel build with one provable theorem per
  family (lattice algebra).

### CI and release infrastructure

- **`.github/workflows/ci.yml`** — full CI pipeline: Format (cargo
  fmt), Clippy (placeholder until host crate lands), Test (placeholder
  until wasmtime harness lands), Rivet artifact validation, AADL
  model (`spar parse`), WIT round-trip (`wasm-tools component wit`),
  Bazel build (`//:scry`) + `wasm-tools validate` on the composed
  component, cargo-deny (licenses / advisories / bans).
- **`.github/workflows/release.yml`** — tag-triggered (`v*`) release
  workflow building the composed `bazel-bin/scry.wasm`, generating a
  CycloneDX SBOM, SHA256SUMS, cosign keyless-OIDC signatures
  (per-asset + bundle), SLSA v1 provenance via
  `actions/attest-build-provenance`, and a GitHub Release with notes
  auto-extracted from this CHANGELOG.
- **`deny.toml`** copied verbatim from the witness/rivet family
  pattern; allows the eight PulseEngine-standard licenses.

### Documentation

- **`README.md`** — falcon/witness aspirational style with a 10-row
  release plan and per-version `tags: [v0.x]` on proposed FEAT artifacts.
- **`docs/intro-to-abstract-interpretation.md`** — friendly explainer
  for readers who've never met "abstract interpretation". `safe_index`
  worked example, what "sound" means, widening for loops, where scry
  fits. ~10 min, no math. Tagged `id: DOC-INTRO-AI`.
- **`docs/architecture.md`** — how scry v0.1 works end-to-end with
  mermaid diagrams: two-component decomposition, 8-layer Bazel build
  pipeline, WAC composition contract, 8-step PulseEngine loop
  status, runtime cross-component probe, Bazel target dep graph.
  Tagged `id: DOC-ARCH-V01`.
- **`docs/roadmap.md`** — per-version plan with research links and
  composition narrative (witness-style).
- **`CHANGELOG.md`** — this file; release.yml extracts version
  sections as GitHub Release notes via awk.

### Known limitations and deferred work

- **No real interval-domain fixpoint** — the scaffold returns a
  hardcoded invariant bundle plus a single diagnostic confirming
  cross-component import wired correctly. Real `wasmparser`-driven
  analysis lands with FEAT-001 acceptance criterion #1 in v0.2.
- **No host wasmtime test harness** — FEAT-001 acceptance criterion
  #3, deferred to v0.2 (drops the Clippy + Test CI placeholders).
- **No Verus + Rocq proof targets** — FEAT-012, deferred to v0.2.
  Toolchain wiring (rules_verus + rules_rocq_rust + nix_repo for
  Rocq) lands first; mechanized soundness for the interval domain is
  v0.9 (FEAT-010).
- **No witness MC/DC integration** — scaffold has too few branches
  to measure usefully; integrate once the real fixpoint lands.
- **No spar-codegen Bazel rule** — per DD-010 the WIT is hand-derived
  from the AADL for v0.1; a CI check that they stay in sync is a
  follow-on task.

### Falsifiable kill-criterion for v0.1.0

This release is wrong if, on any well-formed Wasm Core Model module
the scry-analyzer component is invoked on, the diagnostic in the
returned `analysis-result` reports the lattice cross-component import
as `BROKEN` rather than `alive`. The v0.1 dogfood claim is that the
WIT cross-component import works end-to-end through wac_compose; the
`constant_i32(42)` probe in `crates/scry-analyzer/src/lib.rs` is the
falsifier.

## Earlier

See git history for pre-v0.1 work (initial scope-out + DD-002 closure
in PR #2).

[Unreleased]: https://github.com/pulseengine/scry/compare/v1.1.0...HEAD
[1.1.0]: https://github.com/pulseengine/scry/releases/tag/v1.1.0
[1.0.1]: https://github.com/pulseengine/scry/releases/tag/v1.0.1
[1.0.0]: https://github.com/pulseengine/scry/releases/tag/v1.0.0
[0.9.0]: https://github.com/pulseengine/scry/releases/tag/v0.9.0
[0.8.0]: https://github.com/pulseengine/scry/releases/tag/v0.8.0
[0.7.0]: https://github.com/pulseengine/scry/releases/tag/v0.7.0
[0.6.0]: https://github.com/pulseengine/scry/releases/tag/v0.6.0
[0.5.0]: https://github.com/pulseengine/scry/releases/tag/v0.5.0
[0.4.0]: https://github.com/pulseengine/scry/releases/tag/v0.4.0
[0.3.0]: https://github.com/pulseengine/scry/releases/tag/v0.3.0
[0.2.1]: https://github.com/pulseengine/scry/releases/tag/v0.2.1
[0.2.0]: https://github.com/pulseengine/scry/releases/tag/v0.2.0
[0.1.0]: https://github.com/pulseengine/scry/releases/tag/v0.1.0
