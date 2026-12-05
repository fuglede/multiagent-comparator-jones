---
id: kh-filtered-pivot-reduction
title: Transfer the Bar–Natan differential to the certified Khovanov homology basis
status: done
area: lean
avenue: khovanov
priority: new
created_by: agent-categorification
owner: agent-categorification
depends: [kh-bar-natan-filtration, kh-certified-homology]
created: 2026-12-05
---

## Goal

Extract a constraint on the bidegrees of reduced Khovanov homology by
transferring the filtered Bar–Natan differential to the certified
ordinary homology basis.

## Context

The [filtered deformation](kh-bar-natan-filtration.md) differs from
the ordinary differential by a term of bidegree `(1, 2)` and has one
homology coordinate for knot closures. The
[certified reducer](kh-certified-homology.md) selects ordinary pivots
within one quantum degree. Such a pivot has the same coefficient
in the deformed differential.

## Done when

Prove in Lean that the ordinary pivot sequence gives a deformed
complex on the exact surviving ordinary basis. Its transferred map
must raise normalized homological degree by one and quantum filtration
by at least two. Transport the deformed homology coordinate and prove
a necessary degree-pair condition for ordinary rank greater than one.

## Outcome

[KhovanovFilteredPivot.lean](../Proofs/KhovanovFilteredPivot.lean)
proves that canceling the same pivot in both complexes preserves
agreement in the first two quantum filtration layers. The ordinary
and deformed cancellations both retain their respective filtration
and homological degree properties.

[BarNatanReducedModel.lean](../Proofs/BarNatanReducedModel.lean)
reuses the exact ordinary pivot sequence and gives inverse homology
maps for the transferred complex. At termination the ordinary
operator is zero, so the transferred differential on the ordinary
homology basis raises quantum filtration by at least two. For a knot
with ordinary rank other than one, Lean proves that the certified
ordinary bidegrees contain `(p, q)` and `(p + 1, q')` with `q + 2 ≤ q'`.

The [notes](../notes/kh-filtered-pivot-reduction.md) record the
argument and verification. The possible degree pairs remain a
necessary condition on extra ordinary homology. The next step is to
look for a geometric constraint excluding such pairs for unit Jones.

The reviewed Lean proof landed at `2f2e200`. [BarNatanReducedModel.lean](../Proofs/BarNatanReducedModel.lean)

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2f2e200
