---
id: DOC-REMEDIATION-GUIDANCE-V1
type: spec
status: draft
title: "scry remediation guidance: advisory schema + AI-agent fix-verify loop (v1)"
tags: [remediation, guidance, ai-agent, schema, oracle-gate, v3.1]
references: [FEAT-059, FEAT-060, REQ-018, TE-011]
---

# scry remediation guidance (v1)

FEAT-059/060 ([[REQ-018]]). scry turns its **sound** findings into ranked,
actionable guidance for improving the analyzed code — consumable by a human
(the scry-viz *Guidance* panel) and by an AI agent (the structured
`AnalysisResult.advisories` records described here). This document is the stable
contract an agent codes against.

## 1. The honesty rule (why the class matters)

Guidance must not claim more than the finding behind it. Every advisory is tagged with an **actionability class** that says
exactly how much the finding licenses you to conclude:

| Class | Meaning | What to do | Do NOT |
|---|---|---|---|
| `UnprovenObligation` | scry **could not prove** a trap cannot fire (a POTENTIAL-TRAP), or a resource handle is passed on after a drop | prove it, add a guard, or tighten a bound | do **not** treat it as a confirmed bug |
| `PrecisionGap` | scry **lost precision** (degraded to ⊤ at an unmodelled op) | restructure for analyzability, or accept the limit | do not treat it as a defect in the code |
| `LeverageableFact` | the verdict is PROVEN-SAFE | nothing | do not remove a check whose safety scry did *not* prove |

An agent that promotes an `UnprovenObligation` to "bug" has made the same error
as a tool that claims unsound soundness. The class is the guard against that.

## 2. Advisory record schema

Each entry of `AnalysisResult.advisories` (Rust `Advisory`; sorted by
`(class rank, func_index, pc)`, obligations first):

| Field | Type | Meaning |
|---|---|---|
| `func_index` | u32 | absolute function index (`0`-based; imports occupy the low indices) |
| `pc` | u32 | operator index of the site (`0` for a function-level advisory) |
| `class` | enum | `UnprovenObligation \| PrecisionGap \| LeverageableFact` |
| `code` | string | machine-stable category, e.g. `possible-use-after-drop`, `possible-double-drop`, `div-by-zero`, `signed-overflow`, `out-of-bounds`, `proven-safe`, `unsupported-op`, `unmodeled-branch`, `unmodeled-memory-address`, `unmodeled-control-flow` |
| `detail` | string | human rationale — what was found and why it matters |
| `suggested_action` | string | the concrete change to make |
| `verification` | string | the **oracle** — what re-running scry should show once the fix lands |
| `counterexample` | optional | (FEAT-055; `UnprovenObligation` only) a **candidate** trapping operand assignment — `trigger` (string) + `witness` (list of `{operand, value}`), e.g. `divisor = 0`, or `dividend = INT_MIN` + `divisor = -1`, or `address = <memory size>` |

The `counterexample` is a *candidate* derived from scry's abstract state, which
over-approximates: it is a ready seed for a repro / regression test, **not** a
proof the trap fires (that the divisor's interval *contains* 0 does not prove 0
is *reachable*). Confirming reachability is the deferred full-symbolic tier.

Resolve `func_index` to a name via `AnalysisResult.function_meta` (FEAT-027).
Library-only: not in the WIT mirror or the frozen v1 invariant-JSON contract
(so this schema may evolve independently of that frozen contract).

## 3. The fix-verify loop (for AI agents)

**After an edit, neither `pc` nor `obligation_id` finds the operation again.**
Both can name another operation in the new build. Locate the operation in the
edited code yourself and read the verdict at its new `pc`.

The `verification` field makes each advisory a **checkable task**, to be
checked by running scry again:

```
1. read advisories, highest class first (UnprovenObligation → PrecisionGap → …)
2. for a chosen advisory A:
     a. apply A.suggested_action as a code edit
     b. re-run scry on the edited module
     a′. (optional) seed a regression test from A.counterexample.witness — the
         candidate operand values that would trigger the trap
     c. check A.verification:
          - UnprovenObligation → for a handle: the entry is gone; else the trap_check of the SAME operation is now ProvenSafe
          - PrecisionGap     → the gap at that operation is absent / unreached
     d. if so, scry no longer reports this finding;
        otherwise revert and try another action.
```

A satisfied `UnprovenObligation` oracle (`ProvenSafe`) says that the trap should
not fire on any run, which is more than "tests pass". It is scry's verdict, not a
machine-checked proof; released versions have had wrong ones.
That is the value of gating an agent's edits on scry rather than on tests alone.

Structured-primary (TE-011): agents MUST consume the `advisories` records, not
the rendered HTML — the panel is a human projection of the same data.

## 4. Scope / honesty notes

- Guidance is **finding-driven**: no findings → no obligation advisories
  (a clean module is quiet, not falsely reassured — absence of an advisory is
  not a proof of correctness, only that scry surfaced nothing at that site).
- `LeverageableFact` advisories repeat the verdict and add nothing.
- `suggested_action` is advice, not an auto-applied patch; the agent authors the
  edit and the `verification` oracle judges it.
