---
id: jones-distant-commutation
title: Verify distant Jones commutation and singleton cut grouping
status: done
area: lean
avenue: skein
priority: new
created_by: agent-tqft
owner: agent-tqft
depends: [jones-cycle-and-stabilization]
created: 2026-12-05
---

## Goal

Prove that commuting crossings on distant generators preserves
each normalized Jones coefficient. Use this to arrange the word
around a singleton generator into two ordered generator intervals.

## Context

The [graph and state sum notes](../notes/jones-distant-commutation.md)
describe the contraction between disjoint smoothing rows. The
cyclic-invariance prerequisite supplies both the general graph
projection lemma and coefficient preservation under a change of cut.

## Done when

Check commutation in arbitrary word context for either crossing
sign. Show that the partition at a missing generator and the
resulting singleton cut form preserve both Jones coefficients and
Markov equivalence. Replay the new modules in Lean.

## Outcome

`Jones.DistantResolution.componentCount_commute` gives the exact
circle count comparison for each pair of routings.
`Jones.jonesCoefficient_commute_in_context` matches the four
state terms and accounts for the writhe.
`Jones.GeneratorCut.group` and `Jones.GeneratorCut.group_singleton`
put the word into stable generator blocks and preserve Markov
equivalence and every Jones coefficient. This supplies the word
reduction for comparing the state sum at a singleton cut with
the separate interval closures.

Task lint and the default build passed. The challenge target built
with its existing placeholder. All five new modules passed
`leanchecker` replay and `lake check --from-export`. The four main
theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

The reviewed Lean proof landed at `93af951`. [JonesDistantCommutation.lean](../Proofs/JonesDistantCommutation.lean), [GeneratorCut.lean](../Proofs/GeneratorCut.lean)

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 93af951
