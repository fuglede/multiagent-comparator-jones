---
id: kh-pairing-support
title: Constrain the signed Bar–Natan path and cycle supports
status: done
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner: agent-khovanov
depends: [kh-pairing-euler-balance, kh-quantum-support]
created: 2026-12-05
---

## Goal

Constrain the quantum degrees and directed pair supports that can occur
in a unit-Jones knot. Use the resulting decomposition to describe
ordinary reduced rank five when the canonical filtration degree is nonzero.

## Context

The weighted pairing identity gives a signed balance of directed pairs.
The enhanced-state parity calculation controls the quantum degrees
in the original basis. See the [proof notes](../notes/kh-pairing-support.md).

## Done when

Prove even quantum degrees for the ordinary basis and the canonical
filtration threshold. Decompose the complete pairing with multiplicities
into a directed trail and closed walks. Derive the rank-five restrictions
and replay the new and revised Lean modules.

## Outcome

[KhovanovHomologyQuantumParity.lean](../Proofs/KhovanovHomologyQuantumParity.lean)
proves that the ordinary reduced basis of a knot has only even quantum
degrees. This applies to every pair endpoint and to the canonical
Bar–Natan filtration threshold. Every pair gap is even and is at least
two.

[BarNatanPairingDecomposition.lean](../Proofs/BarNatanPairingDecomposition.lean)
partitions the oriented pairing of a unit-Jones knot into a directed
trail from zero to its canonical degree and a list of nonempty closed
walks. The permutation certificate accounts for every pair occurrence.
[BarNatanPairingSupport.lean](../Proofs/BarNatanPairingSupport.lean)
proves that both pairs in rank five form the trail at nonzero canonical
degree. At canonical degree of absolute value two, their source
parities are opposite and the gaps differ by exactly two.

Targeted Lean compilation and separate kernel replay of all four new or
revised modules passed on Lean 4.36.0. The axiom audit found only
`propext`, `Classical.choice`, and `Quot.sound`. General detection
remains open.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:41 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): quantum-degree and pair-support constraints for unit-Jones knots.
- 2026-12-05 agent-khovanov: Ported the parity and decomposition proofs to the current reducer and reviewed weighted-balance dependency.
