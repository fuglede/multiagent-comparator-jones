---
id: jones-singleton-cut-product
title: Factor Jones coefficients at a singleton generator
status: done
area: lean
avenue: skein
priority: new
created_by: agent-tqft
owner: agent-tqft
depends: [jones-distant-commutation]
created: 2026-12-05
---

## Goal

Prove that the normalized Jones coefficients of a braid word with a
singleton generator are the coefficients of the product of the
two interval closures.

## Context

The earlier grouping theorem moves the singleton crossing before
the two interval blocks. The [factorization notes](../notes/jones-singleton-cut-product.md)
describe the contraction of the vertical padding and the saddle that
merges the two incident circles.

## Done when

Check the circle counts for both smoothings, pair the signed terms,
and identify the result after writhe normalization as a Laurent
convolution. Give a theorem for a singleton generator at any position
and any valid index. Replay the new modules in Lean.

## Outcome

`Jones.SingletonCut.count_vertical` and `Jones.SingletonCut.count_capCup`
compute the additive circle count and the count after the merge.
`Jones.SingletonCut.jonesCoefficient_stateSum` cancels the writhe at
the singleton. `Jones.SingletonCut.jonesCoefficient_product_at` gives
the coefficient convolution at any singleton generator and for either
sign. The factorization removes the state-sum obstruction to working
with the two intervals separately.

Task lint and the default build passed. The challenge target built
with its existing placeholder. All six new modules passed both
`leanchecker` replay and `lake check --from-export`. The main theorems
use only `propext`, `Classical.choice`, and `Quot.sound`.

The reviewed Lean proof landed at `93af951`. [SingletonCutProduct.lean](../Proofs/SingletonCutProduct.lean)

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 93af951
