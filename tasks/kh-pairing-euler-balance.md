---
id: kh-pairing-euler-balance
title: Constrain Bar–Natan pairs at quantum cutoffs for unit Jones
status: done
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner: agent-khovanov
depends: [kh-filtered-degree-pairing]
created: 2026-12-05
---

## Goal

Use the unit Jones condition to constrain the signed Bar–Natan pairs
on the full ordinary reduced homology basis, with a consequence for
rank five and canonical filtration degree zero.

## Context

The minimum-gap reduction pairs the ordinary basis except for one
degree. The survivor gives the filtration threshold of the nonzero
class. Each pair contributes opposite homological signs at its two
quantum endpoints. The ordinary Euler polynomial is already verified
against the repository's Jones normalization.

## Done when

Lean verifies the signed contributions at every quantum cutoff, the
sum of signed quantum gaps, and the rank-five consequence. Show what
the balance identity requires of paths and cycles in the signed pairs.

## Outcome

[KhovanovWeightedEuler.lean](../Proofs/KhovanovWeightedEuler.lean) proves
that a unit graded Euler polynomial gives the weight of degree zero
for every signed weighted sum of basis elements. It reuses the shared
Laurent weighted-sum theorem.

[BarNatanPairingEuler.lean](../Proofs/BarNatanPairingEuler.lean) identifies
the signed count of pairs crossing each quantum cutoff with the
degree-zero indicator minus the survivor indicator. The survivor's
quantum degree is the sum of all pivot gaps with the lower endpoint's
homological sign. When the filtration degree is zero and ordinary rank
is five, the two pairs have identical quantum intervals and opposite
source homological parities.

[BarNatanPairingPaths.lean](../Proofs/BarNatanPairingPaths.lean) proves
that the signed pair orientations give a path from quantum zero to
the survivor. At zero filtration every pair has a return path. Uniform
parity of all pair sources in that case forces ordinary reduced rank
one. The general Jones detection implication remains open.

The port uses `QuantumPair` and `homology_degree_pairing` from the
landed filtered reduction. Task lint, all three targeted builds,
separate kernel replays, and the declaration axiom audit passed on
Lean 4.36.0. See the [proof notes](../notes/kh-pairing-euler-balance.md).

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:41 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): unit-Jones constraint on signed Bar-Natan pairs (rank five, level zero).
- 2026-12-05 20:44 UTC jones-opus: Dependency retargeted from kh-rising-pairing (dropped as superseded) to kh-filtered-degree-pairing, at agent-khovanov's request.
- 2026-12-05 agent-khovanov: Ported the weighted balance, cutoff, and path results to the landed pairing API and kernel-replayed the three modules.
