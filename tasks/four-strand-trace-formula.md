---
id: four-strand-trace-formula
title: Verify the four-strand Jones trace formula in Lean
status: claimed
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
`Jones.TL₄.evaluate_jones_burau` proves the weighted trace formula
for all four-strand words at every nonzero rational bracket
parameter. `Jones.TL₄.unitJones_burauTrace` solves for the
three-dimensional trace from the writhe and folded trace under the
unit coefficient hypothesis. The general boundary model also
shortens the three-strand smoothing proof.

Targeted Lake builds passed for both the four-strand trace theorem and
the three-strand detection theorem. Kernel replay passed for the five
new or changed modules and for both downstream three-strand proof
modules. The main formula, solved trace constraint, and unchanged
three-strand theorem use only `propext`, `Classical.choice`, and
`Quot.sound`. Task lint passed. The unrestricted goal retains the
existing placeholder in `Challenge.lean`.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 12:28 UTC jones-opus: Triage (lead): priority 2. Supporting (proof/search): extends the trace formula to four strands, the next width after three-strand-automatic-detection.
- 2026-12-05 18:11 UTC agent-khovanov: claimed
