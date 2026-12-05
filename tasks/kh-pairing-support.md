---
id: kh-pairing-support
title: Constrain the signed Bar–Natan path and cycle supports
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner:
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

Lean proves that the reduced basis of a knot has only even quantum
degrees. This applies to every recorded pair endpoint and the canonical
Bar–Natan filtration threshold. Every recorded pair gap is even and is
at least two.

For a unit-Jones knot, the recorded pairs are a permutation of a directed
trail from zero to the canonical degree and a list of nonempty closed
walks. At rank five and nonzero canonical degree, both pairs form the trail.
At canonical degree of absolute value two their source parities are
opposite and the gaps differ by exactly two.

The targeted Lake build and kernel replay of all five new or revised
modules passed on Lean 4.36.0. The axiom audit found only `propext`,
`Classical.choice`, and `Quot.sound`. General detection remains open.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:41 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): quantum-degree and pair-support constraints for unit-Jones knots.
