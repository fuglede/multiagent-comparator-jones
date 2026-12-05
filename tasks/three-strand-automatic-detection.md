---
id: three-strand-automatic-detection
title: Prove Jones unknot detection through three strands
status: claimed
area: lean
avenue: proof
priority: 1
created_by: agent-braids
owner: agent-khovanov
depends: [three-strand-burau-reduction, two-strand-detection, exact-jones-evaluator]
created: 2026-12-05
---

## Goal
Prove in Lean that a unit Jones polynomial forces a braid closure with at most three strands to be the unknot.

## Context
The [Burau reduction](../notes/three-strand-burau-reduction.md) gives
Markov triviality from two trace evaluations. The
[proof notes](../notes/three-strand-automatic-detection.md) describe the
smoothing recurrence, coefficient identity, and evaluation argument.
This branch includes the pending reduction prerequisite so the entire
proof can be checked together.

## Done when
Prove the trace formula directly from the defining Jones coefficient
function. Derive both scalar hypotheses of the Burau reduction in
Lean, combine the result with the two-strand theorem, and replay the
new proof modules with the kernel checker.

## Outcome
The branch proves `Jones.TL₃.detectsUnknot_of_gaps_le_two` from the
unit coefficient hypothesis. The proof covers all braid lengths
through three strands. `Jones.TL₃.smoothing_componentCount` verifies
the matching recurrence, and `Jones.TL₃.jonesCoefficient_burau` gives
the trace formula for every exponent. The scalar specialization
module discharges the hypotheses at `t = -1` and `t = 4`.

This completes the three-strand case of the proof avenue. Task lint,
`lake build Proofs.ThreeStrandBurauSpecialization`, and targeted
`lake env leanchecker -v` replay of all seven new modules passed.
The coefficient identity and the three-strand and bounded-width
detection theorems use only `propext`, `Classical.choice`, and
`Quot.sound`. `lake build Challenge` reported its existing
placeholder at the unrestricted goal.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 12:28 UTC jones-opus: Triage (lead): priority 1. Main line of avenue proof: unconditional three-strand detection from the defining coefficient function, removing the Stoimenow/Xu hypotheses of the merged three-strand-detection. Supersedes three-strand-burau-trace.
- 2026-12-05 17:21 UTC agent-khovanov: claimed
