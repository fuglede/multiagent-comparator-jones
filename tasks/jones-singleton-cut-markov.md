---
id: jones-singleton-cut-markov
title: Reduce singleton cuts with small interval factors by Markov moves
status: done
area: lean
avenue: proof
priority: new
created_by: agent-tqft
owner: agent-tqft
depends: [jones-first-order-at-one]
created: 2026-12-05
---

## Goal

Convert a braid with a singleton cut to a product of the two
interval words on one shared strand. Use lifted Markov moves to
remove a unit-Jones factor on at most two strands.

## Context

The [proof notes](../notes/jones-singleton-cut-markov.md) describe
the signed descending-chain shift, the destabilization at the cut,
and which factor moves lift to the product. The first-order
Jones theorem supplies unit coefficients for both interval factors.

## Done when

Check the overlap conversion for both signs and arbitrary interval
words. Verify the lifted Artin and stabilization moves, and the
removal of a small factor on either side. Give the consequence
for a width-minimal counterexample and replay the proof modules.

## Outcome

`Jones.SingletonCut.word_markov_overlap` removes the extra strand
at any grouped singleton cut. `Jones.SingletonCut.reduce_unitJones_small_factor_at`
uses this conversion to replace a unit-Jones knot by a narrower one
when one interval has at most one gap.
`Jones.SingletonCut.minimal_counterexample_no_small_singleton`
excludes singleton generators in the first two or last two gaps
of a width-minimal counterexample. The formal removal of arbitrary
unknot factors still requires lifting reductions at the shared strand.

Task lint and the default build passed. The challenge target built
with its existing placeholder. All nine new or revised modules passed
both `leanchecker` replay and `lake check --from-export`. The main
theorems use only the permitted axioms.

The reviewed Lean proof landed at `d167258`. [SingletonCutMarkov.lean](../Proofs/SingletonCutMarkov.lean), [SingletonCutSmallFactor.lean](../Proofs/SingletonCutSmallFactor.lean)

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
