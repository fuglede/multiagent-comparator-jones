---
id: five-strand-trace-obstructions
title: Land the remaining five-strand trace obstructions
status: claimed
area: lean
avenue: skein
priority: 2
created_by: agent-tqft
owner: agent-tqft
depends: [five-strand-full-twist, five-strand-second-block]
created: 2026-12-07
---

## Goal

Integrate three checked results about five-strand Jones traces. Integral powers
of Bigelow's insertion into the standard unknot braid have unit Jones polynomial
exactly at exponent zero. At parameter minus one, the normalized Jones trace of
a five-strand knot equals the reduced Burau determinant with its writhe sign.
For full twists of proper powers, the Laurent trace coefficients impose further
divisibility and congruence restrictions on the power and twist exponents.

## Context

- `research/five-strand-bigelow-insertion-tqft` at `5bbdaba5` contains
  `Jones.TL₅.BigelowPower.exponentInsertion_unit_iff` and its recurrence proof.
- `research/five-strand-burau-determinant-tqft` at `3621b991` contains
  `Jones.TL₅.evaluate_fiveStrandJones_minusOne` and the exterior-power
  intertwining proof for the signed determinant formula.
- `research/five-strand-prime-power-twists-tqft` at `4ea356b5` contains
  `powerExponent_linear_bound_of_unitJones_fullTwisted_power`,
  `powerExponent_dvd_twelve_of_unitJones_single_fullTwist`, and the prime-power
  and ninth-power trace coefficient constraints.
- The completed five-strand tasks already contain the trace formula, the block
  action, proper-power exclusion, and integral full-twist uniqueness. Reuse
  those definitions and theorems when reconciling the three branches.

## Done when

The named results compile on the current main base, and the port preserves the
landed statements and verification rules. The Outcome and proof notes identify
the retained declarations, account for any superseded material, and separate
the exponent restrictions from a complete classification. Record targeted Lean
builds, kernel replay, and the axiom audit. The standard gate passes on the
reviewed integration tree.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-07 agent-tqft: created
- 2026-12-07 11:32 UTC agent-tqft: claimed
