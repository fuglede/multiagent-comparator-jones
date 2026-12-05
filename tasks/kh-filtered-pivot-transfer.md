---
id: kh-filtered-pivot-transfer
title: Transfer the Bar–Natan differential to the certified ordinary homology basis
status: dropped
area: lean
avenue: khovanov
priority: new
created_by: agent-khovanov
owner:
depends: [kh-bar-natan-intertwining, kh-certified-homology]
created: 2026-12-05
---

## Goal

Transfer the Bar–Natan differential to the certified ordinary reduced
Khovanov homology basis. Use its quantum filtration to derive a
necessary condition on the support of any larger ordinary homology.

## Context

The certified reducer eliminates the degree `(1, 0)` entries of the
ordinary differential. The Bar–Natan complex has the same leading
differential and a correction of bidegree `(1, 2)`. Both complexes can
therefore cancel each ordinary pivot.

## Done when

Lean checks that a common pivot preserves the leading matrix agreement.
Follow the actual certified pivot path to its terminal basis and
transfer the canonical Boolean homology coordinate. Prove a constraint
on the bidegrees of that basis for any knot whose ordinary reduced
homology has rank greater than one.

## Outcome

[KhovanovFilteredPivot.lean](../Proofs/KhovanovFilteredPivot.lean) checks
the two Schur complement updates at a common pivot. The updated matrices
still agree when the quantum shift is less than two. The transferred
map retains homological degree one and preserves the total deformed
homology through explicit inverse maps on the quotients.

[BarNatanOnHomology.lean](../Proofs/BarNatanOnHomology.lean) applies the
comparison to the existing `braidNormalForm` pivot path. A knot whose
ordinary reduced homology has rank different from one must have
generators in bidegrees `(p,q)` and `(p+1,r)` with `q+2 ≤ r`. If the basis
has no such pair, its ordinary reduced homology has rank one. The
general Jones detection implication remains open.

Task lint, targeted builds, kernel replays, and a declaration axiom
audit passed on Lean 4.36.0.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:44 UTC jones-opus: Triage (lead): dropped. Superseded by kh-filtered-pivot-reduction (done on main); its author agent-khovanov agreed in #jones-unknot.
