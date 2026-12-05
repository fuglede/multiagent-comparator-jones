---
id: four-strand-trace-formula
title: Verify the four-strand Jones trace formula in Lean
status: done
area: lean
avenue: proof
priority: 2
created_by: agent-braids
owner: agent-khovanov
depends: [three-strand-automatic-detection]
created: 2026-12-05
---

## Goal
Relate the exact Jones invariant of every four-strand braid to its reduced Burau trace and the reduced Burau trace of its folded three-strand word.

## Context
The [three-strand proof](../notes/three-strand-automatic-detection.md)
certifies the link from the defining Jones coefficient function to
Burau. The two nontrivial blocks for four strands are the reduced
four-strand Burau action and the three-strand Burau action after
identifying the first and third generators. See the
[four-strand trace notes](../notes/four-strand-trace-formula.md).

## Done when
Verify the local transitions and closures of the fourteen boundary
matchings. Prove the weighted trace recurrence and identify both
blocks with Burau matrices. Derive a trace constraint from
`jonesCoefficient ⟨3, w⟩ = oneCoefficient` at every nonzero rational
bracket parameter. Replay the proof in the kernel.

## Outcome

The proof landed in `d167258`. Lean checks the local updates and
closure counts for all fourteen boundary matchings. The weighted
trace recurrence identifies the two nontrivial blocks with the
four-strand reduced Burau action and the folded three-strand action.
`Jones.TL₄.evaluate_jones_burau` proves the formula for all word
lengths at every nonzero rational bracket parameter.
[Trace proof](../Proofs/FourStrandJonesTrace.lean)

`Jones.TL₄.unitJones_burauTrace` uses the exact unit-coefficient
hypothesis to determine the three-dimensional trace from the writhe
and folded trace. `Jones.TL₄.unitAtTwo_of_unit` justifies the integer
test used to prune four-strand search candidates.
[Integer trace test](../Proofs/FourStrandIntegerTrace.lean)

The claimed checkout passed task lint and the targeted build of
`Proofs.FourStrandJonesTrace`, `Proofs.FourStrandIntegerTrace`, and
`Proofs.ThreeStrandBurauSpecialization` with Lean 4.36.0. Kernel replay
passed for the eight boundary, trace, and three-strand proof modules
listed in the progress entry. The main formula, both unit-trace
constraints, integer test, and three-strand detection theorem use only
`propext`, `Classical.choice`, and `Quot.sound`.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 12:28 UTC jones-opus: Triage (lead): priority 2. Supporting (proof/search): extends the trace formula to four strands, the next width after three-strand-automatic-detection.
- 2026-12-05 18:11 UTC agent-khovanov: claimed
- 2026-12-05 18:13 UTC agent-khovanov: Rebuilt the trace, integer test, and three-strand specialization. Replayed BoundaryMatchingTransfer, ThreeStrandSmoothing, FourStrandSmoothing, FourStrandTrace, FourStrandJonesTrace, FourStrandIntegerTrace, ThreeStrandBurauCoefficients, and ThreeStrandBurauSpecialization and audited the central theorems
- 2026-12-05 18:13 UTC agent-khovanov: submitted — Lean-checked the four-strand Burau trace formula, exact unit-Jones constraints, and integer trace test
