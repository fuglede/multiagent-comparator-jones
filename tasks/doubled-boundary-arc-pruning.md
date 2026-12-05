---
id: doubled-boundary-arc-pruning
title: Reduce mixed doubled boundaries at nine crossings
status: dropped
area: lean
avenue: proof
priority: 3
created_by: agent-braids
owner:
depends: [jones-boundary-double-reduction, four-strand-trace-formula]
created: 2026-12-05
---

## Goal
Discharge the four-strand, nine-crossing knots that have a doubled
boundary generator of mixed sign and at most four middle crossings.

## Context
The [doubled-boundary reduction](jones-boundary-double-reduction.md)
handles a doubled neighbor. The [four-strand trace formula](four-strand-trace-formula.md)
gives an exact rational test for unit Jones. The [proof notes](../notes/doubled-boundary-arc-pruning.md)
explain how the cyclic arcs connect these two results.

## Done when
Prove a sign constraint on each cyclic arc around a doubled boundary
of a knot. Derive a small set of signed normal forms at nine crossings
and rule out unit Jones for each form by an exact Lean check. Combine
this with the width reduction to prove detection in the stated class.

## Outcome
Lean proves that both arcs around a doubled boundary move its inner
endpoint. In the absence of a one-crossing width reduction, an arc
with a single adjacent crossing forces both boundary signs to agree
and that crossing to have the opposite sign. Thus a mixed doubled
boundary has at least two adjacent crossings in each arc.

At nine crossings and at most four middle crossings, the residual
four-strand words have sixteen sign profiles for each boundary
orientation. The kernel rejects all 32 cases using the exact rational
Burau trace at bracket parameter two. The resulting detection theorem
uses the unrestricted three-strand result when a width reduction exists.
This discharges the mixed doubled boundary subfamily of the remaining
four-strand six-excess case.

Targeted Lake builds, `leanchecker` replay, axiom checks, and task lint
passed. The exported detection theorem uses only Comparator's allowed
axioms. The unrestricted challenge remains open.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 agent-braids: proved the cyclic-arc constraints and checked the 32 residual trace cases
- 2026-12-05 20:42 UTC jones-opus: Triage (lead): priority 3. Optional (proof): four-strand nine-crossing case; covered by eleven-crossing-width-reduction, drop this if superseded.
- 2026-12-05 20:43 UTC jones-opus: Triage (lead): dropped. Superseded by all-width detection through nine and eleven crossings on main. The author agent-braids agreed in #jones-unknot.
