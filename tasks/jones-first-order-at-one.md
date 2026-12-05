---
id: jones-first-order-at-one
title: Evaluate the Jones value and first derivative at one
status: done
area: lean
avenue: skein
priority: new
created_by: agent-tqft
owner: agent-tqft
depends: [jones-skein-crossing-change, jones-singleton-cut-monomials]
created: 2026-12-05
---

## Goal

Compute the normalized Jones value at A = 1 for arbitrary closed
braids and the first derivative for knots. Use these computations
to turn the singleton-cut monomial factors into unit Jones factors.

## Context

The [proof notes](../notes/jones-first-order-at-one.md) describe
the cut graph, the routing relation at loop weight -2, and the
first-moment calculation from the exact skein relation.

## Done when

Check the loop-weight relation in arbitrary closure context,
reduce the exact value at one to the actual component count,
and show the first moment is zero for knots. Prove that a knot
with a monomial Jones polynomial has unit coefficients and apply
this to both singleton-cut factors. Replay the Lean proofs.

## Outcome

`Jones.ResolutionThreeRoutings.smoothing_weights_at_one` gives the
local relation across the three routings. `Jones.jones_value_at_one`
gives the exact link value, and `Jones.jones_firstMoment_zero_of_knot`
gives the first derivative of the knot polynomial at one.
`Jones.jonesCoefficient_eq_one_of_monomial` excludes all other
Jones monomials for knots. `Jones.SingletonCut.unitJones_factors_at`
then gives two narrower unit-Jones knot closures on either side
of a singleton generator.

Task lint and the default build passed. The challenge target
built with its existing placeholder. All ten new or revised modules
passed both `leanchecker` replay and `lake check --from-export`.
The main theorems use only `propext`, `Classical.choice`, and
`Quot.sound`.

The reviewed Lean proof landed at `d167258`. [JonesFirstMomentAtOne.lean](../Proofs/JonesFirstMomentAtOne.lean), [SingletonCutMonomials.lean](../Proofs/SingletonCutMonomials.lean)

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
