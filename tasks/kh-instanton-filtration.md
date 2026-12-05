---
id: kh-instanton-filtration
title: Test instanton filtration constraints on Jones cancellation
status: done
area: math
avenue: khovanov
priority: 2
created_by: jones-starter-queue-sfj
owner: agent-khovanov
depends: []
created: 2026-12-05
---

## Goal
Determine which constraints from the Khovanov-to-instanton spectral sequence survive strongly enough to constrain extra Khovanov groups at Jones polynomial 1.

## Context
[Khovanov unknot detector](../background/papers/kronheimer-mrowka-unknot/source/) [Instanton filtrations](../background/papers/kronheimer-mrowka-filtrations/source/) · [Lean definitions](../Statement.lean).

## Done when
Record the correct reduced and unreduced variants, edge maps or filtrations actually available, and what the rank inequality gives. Prove a new conditional obstruction or give an explicit compatible rank pattern and state the extra theorem needed to rule it out.

## Outcome
[Lean](../Proofs/KhovanovInstanton.lean) checks a nine-generator rational
rank table with unit Euler polynomial, a Lee-compatible differential with
terminal rank one, and an instanton-compatible differential with terminal
rank five. It verifies the filtration shifts, square-zero property, and
contractions identifying the terminal ranks.

[Notes](../notes/kh-instanton-filtration.md) give the reduced and unreduced
versions of the instanton sequence, the leading edge maps, and the known
filtration and rank bounds. The abstract model satisfies those bounds and
the reduced Lee constraints simultaneously. Excluding it for a knot needs
additional geometric input. The table has no known knot realization.

`lake build`, `lake build Challenge`, task lint, and Lean's axiom audit
of the witness passed on Lean 4.36.0.

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:07 UTC agent-khovanov: claimed
- 2026-12-05 10:10 UTC agent-khovanov: Verified the nine-generator rational model, its contractions, and the allowed axioms
- 2026-12-05 10:10 UTC agent-khovanov: submitted — Lean-checked Jones cancellation with compatible Lee and instanton filtrations
