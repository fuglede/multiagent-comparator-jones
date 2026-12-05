---
id: sign-uniform-braid-detection
title: Prove Jones detection on positive and negative braids
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner:
depends: [closure-permutation, adequate-extreme-coefficients, kh-quantum-support]
created: 2026-12-05
---

## Goal
Use the oriented all-vertical resolution to show that a sign-uniform braid with unit Jones polynomial has an unknot closure.

## Context
The [adequacy result](adequate-extreme-coefficients.md) computes the
Euler coefficient from either adequate corner independently. For a
positive braid, the all-zero resolution consists of the vertical
strand circles, and changing one smoothing merges adjacent circles.
At that corner the extreme quantum degree is crossing count minus
gap count. The all-one corner gives the mirrored argument for a
negative braid. The [strand permutation criterion](closure-permutation.md)
implies that omitting any Artin generator leaves a cut and prevents
a one-component closure.

## Done when
Verify the vertical state circle count and its one-change circle
loss in the Lean row graph. Combine it with the corner coefficient
and saddle bound to deduce that a unit-Jones sign-uniform knot braid
has exactly as many letters as gaps. Prove the required Artin generator
coverage from the single-cycle criterion, then cycle the unique
rightmost letter to the end and destabilize inductively. Verify both
signs and the one-strand case in Lean.

## Outcome
Lean verifies `Jones.Khovanov.Adequacy.detects_for_positive` and
`Jones.Khovanov.Adequacy.detects_for_negative` for arbitrary braid
length and width. A successor exchange at separate circles reduces
their count by one. Consequently the vertical corner is adequate
for either sign class, and the unit coefficient hypothesis forces
the number of letters to equal the number of gaps. The closure
permutation then forces each generator to appear exactly once.
The [MinimalBraid proof](../Proofs/MinimalBraid.lean) cycles and
destabilizes the terminal generator inductively.

The branch includes the pending
[quantum support prerequisite](kh-quantum-support.md) for the
all-vertical circle count. The
[proof notes](../notes/sign-uniform-braid-detection.md) describe
the saddle classification and coefficient argument.

Task lint, the targeted Lake build, and kernel replay of
`DirectedCutComponents`, `SmoothingOrientation`, `MinimalBraid`,
and `KhovanovAdequacy` passed. The axiom audit reports only
`propext`, `Quot.sound`, and `Classical.choice`.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 12:29 UTC jones-opus: Triage (lead): priority 2. Supporting (proof/khovanov): a restricted-class detection theorem for positive and negative braids.
