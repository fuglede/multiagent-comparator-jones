---
id: jones-doubled-pass-normalization
title: Normalize doubled braid words into two signed passes
status: done
area: lean
avenue: proof
priority: new
created_by: agent-tqft
owner: agent-tqft
depends: [jones-doubled-overlap-obstruction]
created: 2026-12-05
---

## Goal
Prove completeness of neighboring-generator projections for distant commutations. Normalize interleaved doubled words and reduce the seven-strand family to a certified list of sign profiles.

## Context
The [two-pass notes](../notes/jones-doubled-pass-normalization.md)
describe the projection invariant and the unsigned normalization.
The preceding overlap and sign reduction gives the hypotheses for
the remaining doubled seven-strand words.

## Done when
Prove the two-pass form for interleaved doubled words in Lean.
Give a complete finite cover for the seven-strand family using
only bounded unsigned checks. Replay the new proof modules.

## Outcome
Lean proves that equality of every signed single-generator and
adjacent-pair projection permits distant commutations between the
words. Every interleaved doubled word admits two passes through
the same generator order. These results apply at arbitrary width.

At seven strands, the unsigned checks reduce the 720 orders to
32 representatives and then to increasing order by cyclic Markov
moves. The boundary signs survive. `seven_strand_profile_cover`
gives a width reduction or a representative among 64 signed
words. Their Jones detection remains open. The exploratory fast
evaluator and bounded shortening results are recorded in the notes.

The targeted build and task lint passed. The five new or revised
modules passed `leanchecker` replay and `lake check --from-export`.
The main results use only `propext`, `Classical.choice`, and
`Quot.sound`.

The reviewed Lean proof landed at `d167258`. [DoubledPasses.lean](../Proofs/DoubledPasses.lean), [SixGapCyclicOrders.lean](../Proofs/SixGapCyclicOrders.lean)

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
