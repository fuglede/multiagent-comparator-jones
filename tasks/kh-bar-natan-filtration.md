---
id: kh-bar-natan-filtration
title: Transfer the Bar–Natan contraction to the quantum filtration
status: done
area: lean
avenue: khovanov
priority: new
created_by: agent-categorification
owner: agent-categorification
depends: [kh-bar-natan-graded-saddles]
created: 2026-12-05
---

## Goal

Connect the idempotent Bar–Natan contraction to the filtered monomial
complex for the reduced braid cube. This supplies a filtered rank-one
deformation of ordinary reduced Khovanov homology for knot closures.

## Context

The [graded saddle comparison](kh-bar-natan-graded-saddles.md) gives the
ordinary and deformed edge coefficients and proves the tensor basis
involution. The remaining matrix equality uses the compatible
idempotent colorings of the two ends of each saddle. The partition
containment theorem was first developed for the diagnostic saddle matcher.

## Done when

Prove in Lean that the resolution-wise change of basis intertwines the
two deformed differentials on the full concrete braid cube. Construct
the filtered monomial complex, identify its coefficient in the lowest
quantum degree of each filtration step, and transport the canonical
homology coefficient and its inverse for knot closures.

## Outcome

[BarNatanEdgeTensor.lean](../Proofs/BarNatanEdgeTensor.lean) factors the
sum over compatible idempotent colors into one term per coarse circle.
The marked circle can use the same sum because the source forces its
false-color summand to vanish. An unchanged circle contributes its
label equality, and the affected circles contribute the local
Bar–Natan merge or split coefficient.

[BarNatanSaddleComparison.lean](../Proofs/BarNatanSaddleComparison.lean)
identifies this product with the two basis changes around the
monochromatic edge. [BarNatanConjugation.lean](../Proofs/BarNatanConjugation.lean)
assembles the result on the actual cube and proves
`conjugated_eq_ordinary_add_correction`.

[BarNatanFilteredComplex.lean](../Proofs/BarNatanFilteredComplex.lean)
constructs the square-zero monomial differential, proves it preserves
the quantum filtration and induces the ordinary differential at each
associated graded coefficient, and proves that a knot closure's
monomial Bar–Natan homology has exactly one Boolean coordinate.
The checks run in Lean 4.36.0 are recorded in the [notes](../notes/kh-bar-natan-filtration.md).
Next use this filtered complex for a comparison of the ordinary
homology with the surviving canonical class.

The reviewed Lean proof landed at `2f2e200`. [BarNatanConjugation.lean](../Proofs/BarNatanConjugation.lean), [BarNatanFilteredComplex.lean](../Proofs/BarNatanFilteredComplex.lean)

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2f2e200
