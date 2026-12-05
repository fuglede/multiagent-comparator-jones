---
id: kh-bar-natan-intertwining
title: Intertwine the two reduced Bar–Natan braid differentials
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner:
depends: [kh-bar-natan-graded-saddles]
created: 2026-12-05
---

## Goal

Intertwine the ordinary-basis and idempotent-basis Bar–Natan maps on
the full reduced braid cube. Use the resulting filtered complex to
connect ordinary Khovanov homology to the rank-one endpoint for knots.

## Context

The graded saddle proposal identifies both coefficient sums and proves
the grading of the deformation term. The change of basis is already a
linear involution on the full cochains. It remains to compare the
composites at each smoothing edge.

## Done when

Lean proves the intertwining identity for all braid cochains, checks
square zero in the ordinary circle basis, and identifies the degree-zero
quantum part with the ordinary differential. For knot closures, Lean
transfers the inverse maps between the deformed homology and `Bool`.

## Outcome

[BarNatanLocalIntertwining.lean](../Proofs/BarNatanLocalIntertwining.lean)
compares the two composites through a smoothing saddle. A proof using
the actual cut components reduces each intermediate-state sum to the
four label pairs at the saddle, with the appropriate joined and marked
conditions. The contributions of all unchanged circles factor out.

[BarNatanIntertwining.lean](../Proofs/BarNatanIntertwining.lean) sums the
edge identities and proves that the two full braid differentials are
conjugate by the verified tensor matrix.

[BarNatanFilteredComplex.lean](../Proofs/BarNatanFilteredComplex.lean)
proves square zero in the ordinary circle basis. Its descending quantum
filtration has the original Khovanov differential on the associated
graded complex. The total deformed homology of a knot closure has one
`Bool` coordinate, with inverse maps checked on the actual quotient.
A rank constraint on ordinary homology for braids with unit Jones
coefficients remains open.

Task lint, targeted builds, kernel replays, and a declaration axiom
audit passed on Lean 4.36.0.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:41 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): connects ordinary Khovanov homology to the rank-one Bar-Natan endpoint on the full cube.
