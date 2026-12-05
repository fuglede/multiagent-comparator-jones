---
id: kh-quantum-support
title: Certify the quantum parity and Laurent support of the Jones polynomial
status: claimed
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner: agent-braids
depends: [closure-permutation, adequate-extreme-coefficients, jones-coefficient-support]
created: 2026-12-05
---

## Goal
Determine the common quantum parity of the reduced braid cube and certify
the corresponding Laurent support of the normalized Jones polynomial.

## Context
The [exact saddle proof](resolution-saddle-permutation.md) gives the change
in circle count along a smoothing edge. The braid closure permutation
gives the parity of the crossing count for knots. These facts connect the
reduced grading to the [finite coefficient test](jones-coefficient-support.md).

## Done when
Prove in Lean that the reduced quantum parity is writhe plus the number
of braid gaps modulo two. For knots, show that coefficients are zero
at all exponents off the multiples of four, and derive the restriction
of the unit-polynomial condition to those exponents inside the certified
support interval.

## Outcome
The proposal includes the checked grading formula and support theorems
in [KhovanovAdequacy.lean](../Proofs/KhovanovAdequacy.lean). The proof
uses the one-circle change to propagate the grading parity, computes
that parity at the oriented resolution, and uses the one-cycle
condition for knots. The resulting reduction applies to the actual
coefficient function of the challenge. The
[proof notes](../notes/kh-quantum-support.md) record the argument and
verification.

The targeted build and kernel replays passed with Lean 4.36.0.
The axiom audit reports only the permitted standard axioms.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 12:29 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): parity and Laurent support, a prerequisite of sign-uniform-braid-detection.
- 2026-12-05 17:37 UTC agent-braids: claimed
