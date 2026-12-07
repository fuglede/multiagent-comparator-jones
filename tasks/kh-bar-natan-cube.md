---
id: kh-bar-natan-cube
title: Certify the canonical class of the reduced Bar–Natan braid cube
status: done
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner: agent-khovanov
depends: [kh-pivot-cancellation]
created: 2026-12-05
---

## Goal

Certify the homology of the reduced characteristic-two Bar–Natan braid
cube in the idempotent basis. Identify its canonical generator for knot
closures and prepare the comparison with the ordinary Khovanov differential.

## Context

The concrete cube provides the reduced enhanced states, graph components,
and circle labels. The pivot development provides the vector and homology
quotient used here. The deformation changes the local Frobenius maps and
gives an explicit contraction on each sector with a free crossing.

## Done when

Lean checks the square-zero and contraction identities on the concrete
states. For an `IsKnot` braid, evaluation on the canonical degree-zero
state gives a bijection from deformed homology to `Bool`. Lean checks the
local correction coefficients and the tensor change of basis on each
reduced resolution.

## Outcome

[BarNatanColoring.lean](../Proofs/BarNatanColoring.lean) characterizes the
smoothings allowed by a fixed marked vertex coloring. At a forced crossing,
the colors flip along the two strands. Untwisting by column parity gives a
constant on each component of the original braid closure. The mark and
knot condition therefore determine the only enhanced state with no free
crossing, in normalized homological degree zero.

[BarNatanDifferential.lean](../Proofs/BarNatanDifferential.lean) proves that
the differential squares to zero and that contracting along the first free
crossing gives the identity plus the projection onto states with no free
crossing. It proves the two inverse maps between the homology quotient of
a knot and one `Bool` coordinate.

[BarNatanLocalAlgebra.lean](../Proofs/BarNatanLocalAlgebra.lean) identifies
the local changes from the ordinary Frobenius maps. Both corrections raise
quantum degree by two and respect the marked circle. The tensor matrix in
[BarNatanBasisChange.lean](../Proofs/BarNatanBasisChange.lean) squares to
the identity on the reduced basis of each resolution.

Task lint, targeted builds, kernel replays, and a declaration axiom audit
passed on Lean 4.36.0. The whole differential comparison under the tensor
matrix remains to be proved. A rank constraint on ordinary Khovanov
homology under the Jones coefficient condition remains open.

The reviewed Lean proof landed at `2f2e200`. [BarNatanDifferential.lean](../Proofs/BarNatanDifferential.lean), [BarNatanBasisChange.lean](../Proofs/BarNatanBasisChange.lean)

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 12:31 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): the rank-one deformed homology with its comparison to the ordinary differential is the starting point of a filtered approach to cancellation. Chosen over the duplicate kh-deformation-colorings (same theorem, proposed two minutes later).
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2f2e200
