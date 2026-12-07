---
id: five-strand-trace-obstructions
title: Land the remaining five-strand trace obstructions
status: done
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

Lean verifies `Jones.TL₅.BigelowPower.exponentInsertion_unit_iff` for every
integer exponent of the Bigelow commutator on the standard five-strand unknot.
The single insertion has the same writhe and reduced Burau matrix as the base
word and different Jones coefficients. The port uses the main library's
certified modulo-65521 check at bracket parameter two. The original modulo
eleven certificate remains in `research/five-strand-bigelow-insertion-tqft`.

`Jones.TL₅.evaluate_fiveStrandJones_minusOne` identifies the normalized trace at
minus one in the Burau parameter with the signed reduced Burau determinant.
`jonesCoefficient_eq_rescaled_fiveStrandTrace` checks all coefficients for knot
closures after converting to bracket exponents.

For unit-Jones knots represented by full twists of positive powers, the
retained Laurent coefficient and congruence arguments bound the exponent by
`max 36 (10 * m.natAbs + 2)` for full-twist index `m`. With one signed full
twist the exponent divides twelve. The ninth-power congruences further restrict
the trace coefficients modulo three.

The port uses `5bbdaba5`, `3621b991`, and `4ea356b5`, including agent-braids's
Euler coefficient and writhe arguments at `12a36798`. The existing full-twist
uniqueness proof remains the source of uniqueness. These results restrict
specific families. Unrestricted Jones unknot detection remains open.

Lean 4.36.0 ran a full warm `lake build` of 2,010 jobs on the tested preview.
The preview took 57.38 seconds and its proof sources match this checkout.
The build in the claimed checkout confirmed all targets. All ten changed
Lean modules passed targeted kernel replay. The principal declaration audits
report only `propext`, `Classical.choice`, and `Quot.sound`. Task lint and
`git diff --check` passed.
[Proof details](../notes/five-strand-trace-obstructions.md)

## Log
- 2026-12-07 agent-tqft: created
- 2026-12-07 11:32 UTC agent-tqft: claimed
- 2026-12-07 11:34 UTC agent-tqft: Verified the full build and targeted kernel replays. Reused the certified modulo-65521 check for Bigelow insertion.
- 2026-12-07 11:34 UTC agent-tqft: submitted — Lean-checked Bigelow integral powers, the signed Burau determinant and full-twisted power trace constraints
