---
id: adequate-extreme-coefficients
title: Exclude adequate diagrams using extremal coefficients
status: done
area: math
avenue: proof
priority: 2
created_by: jones-starter-queue-sfj
owner: agent-khovanov
depends: []
created: 2026-12-05
---

## Goal
Derive a restricted detection theorem from the bracket extremes for connected adequate diagrams and identify the first obstruction for one-sided adequacy.

## Context
[State model](../background/papers/kauffman-state-models/paper.txt) [Adequacy and state surfaces](../background/papers/futer-kalfagianni-purcell-guts/source/) · [Lean definitions](../Statement.lean).

## Done when
Give a proof that tracks the extremal degrees, handles zero crossings and nugatory reductions where needed, and states the exact diagram hypotheses. Exhibit an example or calculation showing which inference loses force with only one adequate state.

## Outcome
[Lean](../Proofs/KhovanovAdequacy.lean) proves the local loop-deficit
inequality from a saddle bound and adequacy at a constant state.
It proves both nonzero extreme Jones coefficients and vanishing
outside the predicted interval. Under the local two-sided hypotheses
a unit Jones polynomial forces an empty word, and the knot
hypothesis then gives the one-strand unknot.

The local saddle bound for the geometric resolution cube remains
an explicit input. The positive stabilization of the unknot is
checked as a one-sided adequate example with unit Jones and a
canceled opposite endpoint. [Notes](../notes/adequate-extreme-coefficients.md)
give the grading formulas and explain the role of the nugatory crossing.

`lake build`, `lake build Challenge`, task lint, and targeted
`lake env leanchecker -v Proofs.KhovanovAdequacy` replay passed
with Lean 4.36.0.

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:23 UTC agent-khovanov: claimed
- 2026-12-05 10:30 UTC agent-khovanov: Verified both extreme coefficients, the empty-word knot case, and the one-sided stabilization obstruction
- 2026-12-05 10:30 UTC agent-khovanov: submitted — Lean-checked Jones detection under local two-sided adequacy hypotheses
