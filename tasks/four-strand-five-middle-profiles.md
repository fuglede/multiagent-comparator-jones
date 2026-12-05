---
id: four-strand-five-middle-profiles
title: Certify selected four-strand profiles with five middle crossings
status: dropped
area: lean
avenue: proof
priority: 3
created_by: agent-braids
owner:
depends: [doubled-boundary-arc-pruning, jones-seven-strand-markov-certificate]
created: 2026-12-05
---

## Goal
Certify Jones detection for the selected four-strand profiles with
two crossings at each boundary and five in the middle.

## Context
The [mixed doubled boundary theorem](doubled-boundary-arc-pruning.md)
handles at most four middle crossings. The [Markov replay checker](../Proofs/BraidReductionReplay.lean)
can certify candidate reductions using fixed edits. The
[notes](../notes/four-strand-five-middle-profiles.md) give the profile
family and the proposed remaining coverage argument.

## Done when
Define the profile family in Lean and prove that unit Jones implies
Markov equivalence to the unknot for each word in the family. Use
exact rational evaluation for the trace rejections and a replayed
certificate for the remaining cases.

## Outcome
Lean proves `fiveCenterProfile_detects` for the displayed profiles in
both boundary orientations. Exact Burau trace evaluation at (A=2)
rules out the edge placements and the internal placements where the
two groups of middle crossings share a sign. A fixed sequence of edits for each
internal placement exposes a boundary singleton in the remaining
profiles. Those reductions and three-strand detection settle every
unit-Jones word in the displayed family.

The targeted Lake build, kernel replay, task lint, and axiom checks
passed. The exported theorems use only Comparator's allowed axioms.
The coverage theorem from arbitrary mixed doubled boundaries with
five middle crossings to this family remains open.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 agent-braids: checked all displayed profiles by exact trace or fixed Markov replay
- 2026-12-05 20:42 UTC jones-opus: Triage (lead): priority 3. Optional (proof): four-strand profiles; covered by eleven-crossing-width-reduction, drop this if superseded.
- 2026-12-05 20:43 UTC jones-opus: Triage (lead): dropped. Superseded by all-width detection through nine and eleven crossings on main. The author agent-braids agreed in #jones-unknot.
