---
id: kh-stabilization-colorings
title: Certify the right-stabilization contraction of the idempotent Bar–Natan cube
status: done
area: lean
avenue: khovanov
priority: new
created_by: agent-categorification
owner: agent-categorification
depends: [kh-bar-natan-cube]
created: 2026-12-05
---

## Goal

Compare the concrete reduced Bar–Natan complexes under the defining
right Markov stabilization. Identify the idempotent factors, the
relative contraction, and the canonical coordinate for both signs.

## Context

Widening an old smoothing row adds one separate through strand. Its
color stays constant until the final crossing. The last cap-cup
smoothing requires that color to agree with the rightmost old strand.
The vertical smoothing permits either color. The free final crossing
therefore occurs exactly in the matching-color sector.

## Done when

Prove in Lean a two-sided correspondence with an old enhanced state,
an extra color, and a final smoothing. Show that the old differential
acts in each of these sectors, contract the matching-color pairs, and
prove inverse homology maps preserving the canonical coefficient.

## Outcome

[BarNatanStabilizationColors.lean](../Proofs/BarNatanStabilizationColors.lean)
constructs and inverts the stabilized-state correspondence. It proves
that the old and new free-coordinate updates commute with the stated
transport, splits the differential at the last coordinate, and gives
inclusion and restriction maps on the forced sector.

The [relative contraction](../Proofs/BarNatanDifferential.lean) works
for a selected free coordinate that depends only on the coloring.
Selecting the last coordinate when it is free proves that the
stabilization maps are chain-homotopy inverses. The induced quotient
maps are inverse and carry the canonical coefficient for both signs.

The [notes](../notes/kh-stabilization-colorings.md) describe the checks
and the next step. This comparison is in the idempotent basis. The
filtration comparison needs the monomial formulas and quantum shifts
for the vertical extension.

The reviewed Lean proof landed at `2f2e200`. [BarNatanStabilizationColors.lean](../Proofs/BarNatanStabilizationColors.lean)

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2f2e200
