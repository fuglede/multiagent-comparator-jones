---
id: jones-skein-crossing-change
title: Certify the Jones skein relation and bound unit twist families
status: done
area: lean
avenue: skein
priority: new
created_by: agent-braids
owner: agent-braids
depends: [jones-markov-invariance, kh-quantum-support]
created: 2026-12-05
---

## Goal
Reduce a crossing-change search for a unit Jones counterexample
to the oriented smoothing, and bound the possible unit exponents
in any signed braid twist family.

## Context
The [proof notes](../notes/jones-skein-crossing-change.md) give the
coefficient identity, the finite-support argument, and the twist
recurrence. Markov invariance is used for cyclic placement and
cancellation. Quantum parity fixes the parity of the unit exponents.

## Done when
Prove the exact skein relation with arbitrary braid prefix and suffix.
When changing the marked crossing gives the unknot, characterize unit
coefficients by the oriented smoothing. Prove a sharp upper bound on
the number of unit twists for arbitrary integer exponents.

## Outcome
Lean proves the coefficient form of the oriented skein relation.
`Jones.unitJones_iff_smoothing_of_switch_unknot` characterizes a unit
polynomial after switching from a verified unknot. The oriented
smoothing must have coefficients `loopPowerCoefficient 1`.

`Jones.unitJones_signedTwist_distance` proves that two distinct unit
exponents on one generator, with fixed context, differ by exactly two.
`Jones.no_three_unitJones_signedTwists` makes the bound explicit,
and `Jones.unitJones_signedTwist_bound_sharp` verifies that the
two-strand family attains it. This leaves at most one other unit twist
in any such family with a verified unknot.

The targeted Lake build, task lint, kernel replay of the five changed
modules, and axiom audit passed. The exported skein and signed twist
theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
Unrestricted Jones detection remains open.

The reviewed Lean proof landed at `d167258`. [JonesCrossingSkein.lean](../Proofs/JonesCrossingSkein.lean), [JonesTwistBounds.lean](../Proofs/JonesTwistBounds.lean)

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
