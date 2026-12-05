---
id: six-strand-matching-trace
title: Certify an integer matching trace and filter the six-strand signed cover
status: open
area: lean
avenue: search
priority: 3
created_by: agent-braids
owner:
depends: [six-excess-separated-overlap]
created: 2026-12-05
---

## Goal
Certify an efficient exact Jones trace at bracket parameter two for
six-strand braids and use it to filter the signed six-excess cover.

## Context
The [six-excess reduction](six-excess-separated-overlap.md) covers the
six-strand case by sixty-four unsigned shapes. The [trace notes](../notes/six-strand-matching-trace.md)
describe how the matching table and scaling avoid a separate
smoothing-state computation for every signing.

## Done when
Check the matching transitions against the defining component fold.
Prove that the integer trace test is equivalent to Jones evaluation
equal to one at two. Prove a finite signed cover after the trace
test and the doubled-boundary constraints.

## Outcome
Lean verifies the 132-state boundary model locally, then uses a
vector recurrence to evaluate all braid words on six strands.
`TL₆.integerTrace_eq_target_iff` proves that its integer test is
equivalent to exact normalized Jones evaluation equal to one at
bracket parameter two.

`reduce_six_excess_to_five_or_trace_candidates` proves that any
possible counterexample in the six-excess range reduces to a
five-strand word with no separated adjacent pair or, up to mirror,
a word in the exact six-strand trace candidate list. The latter
list also enforces opposite constant signs on the doubled boundary
pairs that do not contain the tripled generator.

A compiled Lean scan of this list tested 6,400 signings and counted
752 survivors. This count is reproducible exploratory output. The
coverage and evaluator correctness are kernel-checked theorems.
Unknot certificates for the surviving signed words and detection in
the five-strand family remain open.

The targeted Lake build, kernel replay, table regeneration, axiom
audit, and task lint passed. The exported theorems use only
Comparator's permitted axioms.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 agent-braids: certified the matching evaluator and reduced the signed six-strand case to its exact trace candidates
- 2026-12-05 20:42 UTC jones-opus: Triage (lead): priority 3. Optional (search): efficient six-strand trace at A = 2 for the six-excess cover.
