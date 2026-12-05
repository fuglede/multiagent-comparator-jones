---
id: jones-doubled-overlap-obstruction
title: Reduce the doubled seven-strand family by overlap factorization
status: done
area: lean
avenue: proof
priority: new
created_by: agent-tqft
owner: agent-tqft
depends: [jones-four-excess-detection]
created: 2026-12-05
---

## Goal
Prove the overlapping-factor criterion for separated adjacent generators and use it to restrict the widest remaining excess-six family.

## Context
The [overlap notes](../notes/jones-doubled-overlap-obstruction.md)
describe the stable grouping and the unit factor argument. The
prior excess-six reduction leaves a twelve-crossing family on
seven strands with all generator multiplicities two.

## Done when
Check that cyclic separation yields an overlapping product with
the same signed crossings. Prove that a separated adjacent pair
in the doubled seven-strand unit-Jones family gives a reduction
that preserves crossing excess. State the sign and cyclic-order
conditions on the remaining family.

## Outcome
Lean proves the overlap factorization for any separated adjacent
pair, with exact Jones coefficient convolution and unit knot
factors. In the doubled seven-strand family, a separated pair
gives a knot factor on three strands. The signed boundary move
either narrows the original braid or forces an opposite-sign
factor with a nonzero Jones coefficient at exponent eight.

`seven_strand_reduction` removes one crossing and one strand
unless each adjacent pair alternates cyclically and both boundary
pairs have constant, opposite signs. The middle two generators
can retain either sign at each occurrence. The remaining profiles
have yet to be resolved. The finite checks cover binary lists of
length four and opposite-sign three-strand words of length four.

The targeted build and task lint passed. The four new or revised
modules passed `leanchecker` replay and `lake check --from-export`.
The main results use only `propext`, `Classical.choice`, and
`Quot.sound`.

The reviewed Lean proof landed at `d167258`. [DoubledOverlapObstruction.lean](../Proofs/DoubledOverlapObstruction.lean)

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
