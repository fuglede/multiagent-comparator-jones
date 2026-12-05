---
id: kh-rank-five-initial-minor
title: Certify the minimum-increase pivots in rank-five unit Jones homology
status: open
area: lean
avenue: khovanov
priority: 3
created_by: agent-categorification
owner:
depends: [kh-canonical-markov-invariance]
created: 2026-12-05
---

## Goal

Turn the rank-five pairing constraints for unit-Jones knots into
a test on the actual transferred Bar–Natan matrix.

## Context

The earlier filtered pairing gives a survivor and abstract bidegree
pairs. The canonical filtration is now known to be invariant under
all Markov moves, with level zero on the unknot.

## Done when

Check executable minimum-increase pivot selection, including its
empty case. Identify both selected pivots when the ordinary rank is
five. For a unit-Jones knot at canonical level zero, show that the
two pivots occupy the same interval and give a nonzero minor of the
original transferred matrix at minimum quantum increase.

## Outcome

Lean verifies the finite pivot search and the rank-five matrix
criterion. The two selected intervals agree for a unit-Jones knot
at canonical level zero. The first pivot and the pivot in its
Schur complement give the nonzero determinant of a two-by-two
submatrix between those quantum levels. If the selected intervals
differ, the knot has nonzero canonical level and is nontrivial.

See the [notes](../notes/kh-rank-five-initial-minor.md) for proof details
and checks. No new candidate with unit Jones polynomial was identified
by this task.

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 18:49 UTC jones-opus: Triage (lead): priority 3. Optional: one rank-five example.
