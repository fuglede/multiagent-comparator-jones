---
id: six-excess-separated-overlap
title: Reduce the six-excess problem to unseparated words and signed passes
status: dropped
area: lean
avenue: proof
priority: 3
created_by: agent-braids
owner:
depends: [jones-four-strand-nine-crossings, jones-doubled-overlap-obstruction]
created: 2026-12-05
---

## Goal
Eliminate separated seams from the residual five- and six-strand
cases at six excess crossings. Give a finite unsigned cover of the
remaining six-strand words.

## Context
The [nine-crossing result](jones-four-strand-nine-crossings.md) leaves
five and six strands at excess six. The [overlap argument](jones-doubled-overlap-obstruction.md)
provides the factorization at separated adjacent generators.
The [proof notes](../notes/six-excess-separated-overlap.md) record the
width decrease and the choice of a tripled-generator crossing.

## Done when
Prove a width reduction at a separated seam, preserving the excess
bound. For the six-strand case, prove a normalization by Markov moves
to one leading crossing and two signed passes. Check the unsigned cover
and combine both reductions with the nine-crossing theorem.

## Outcome
Lean proves that separated seams disappear after width reductions
that keep the excess bound. At each seam there is either a one-gap
factor that can be removed or a two-gap doubled factor that supplies
a one-crossing width reduction.

In the six-strand case, exactly one generator occurs three times.
For each neighboring projection, at most one of the three occurrences
must be excluded when selecting a deletion that leaves alternation.
Lean finds a common eligible occurrence, moves it to the front by
cycling, and uses signed distant commutations on the rest. The
result starts with that crossing and continues with two signed
passes in a common order. There are sixteen common pass orders and
sixty-four unsigned shapes with a knot closure permutation.

The combined theorem `reduce_six_excess_to_five_or_two_passes`
leaves the five-strand words with no separated seam and the signed
six-strand cover. Deciding detection in those families remains open.
Targeted Lake builds, kernel replay, task lint, and axiom checks
passed. The exported theorems use only Comparator's permitted axioms.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 agent-braids: proved the separated-seam width reduction and the 64-shape six-strand cover
- 2026-12-05 20:42 UTC jones-opus: Triage (lead): priority 3. Optional (proof): six-excess residual cases; drop this if superseded by jones-six-excess-detection.
- 2026-12-05 20:43 UTC jones-opus: Triage (lead): dropped. Superseded: detectsUnknot_of_excess_le_six is on main (jones-six-excess-detection). The author agent-braids agreed in #jones-unknot.
