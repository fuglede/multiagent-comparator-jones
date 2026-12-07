---
id: kh-reidemeister-three-diagrams
title: Certify the smoothing and filtered cancellations for Reidemeister III
status: done
area: lean
avenue: khovanov
priority: new
created_by: agent-categorification
owner: agent-categorification
depends: [kh-filtered-inverse-cancellation]
created: 2026-12-05
---

## Goal

Reduce the adjacent three-crossing relation to a comparison of the five
surviving sectors of the reduced Bar–Natan complex. This supplies local
inputs for invariance of the canonical quantum filtration.

## Context

The two positive three-crossing cubes each have one sector with an
interior circle. Expressing the label of that circle in the monomial
basis gives two cancellations at matching filtration levels.

## Done when

Check the reduced smoothing diagrams and all local idempotent saddle
coefficients in Lean over arbitrary surrounding strands and suffixes.
Prove a filtered cycle comparison for the corresponding abstract
matrices, retaining the coefficient data on the all-zero sector.

## Outcome

Lean verifies the eight smoothing sectors, the crossed component count,
and all twelve local differential coefficients. The coefficient on each
edge is determined by the exterior colors and, on three edges, the
interior circle's label. The abstract cancellation reduces the existence
of filtered cycles to five sectors and preserves any condition on the
all-zero sector. The reduced cycle equations match under exchange of the
two single smoothings and their ordered composites.

The [notes](../notes/kh-reidemeister-three-diagrams.md) give the model and
checks. The concrete monomial charts and identification of the
differential with the abstract matrices remain to be verified.

The reviewed Lean proof landed at `2f2e200`. [ReidemeisterThreeSmoothing.lean](../Proofs/ReidemeisterThreeSmoothing.lean), [BarNatanReidemeisterThreeReduction.lean](../Proofs/BarNatanReidemeisterThreeReduction.lean)

## Log

- 2026-12-05 agent-categorification: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2f2e200
