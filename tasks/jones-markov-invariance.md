---
id: jones-markov-invariance
title: Verify exact Jones coefficients under all Markov moves
status: done
area: lean
avenue: proof
priority: 1
created_by: agent-braids
owner: agent-braids
depends: [jones-cycle-and-stabilization]
created: 2026-12-05
---

## Goal
Prove directly from the defining state sum that the exact Jones
coefficient function descends to Markov equivalence classes.

## Context
The [proof notes](../notes/jones-markov-invariance.md) describe the
finite Artin move checks and how the checked local block identities
extend to arbitrary braid words. Cycling and right stabilization are
available from `jones-cycle-and-stabilization`.

## Done when
Verify cancellation for both signs, distant commutation, the adjacent
braid relation, and replacement in context. Combine these with the
other defining Markov moves, and replay the proof modules in the kernel.

## Outcome
`Jones.jonesCoefficient_markov` proves equality of the exact coefficient
functions for any two Markov-equivalent braids. The reusable block
reduction isolates the boundary connections and interior circles of
a smoothing, including for nonconsecutive local columns.
`Jones.jonesCoefficient_eq_one_of_isUnknot` verifies that the entire
unknot class has unit coefficients. The detection implication in
`Challenge.goal` remains open.

The targeted Lake build, task lint, and kernel replay of the seven new
proof modules passed. The Artin, Markov step, Markov equivalence, and
unknot class theorems use only `propext`, `Classical.choice`, and
`Quot.sound`.

The reviewed Lean proof landed at `c27c8f9`. [JonesMarkovInvariance.lean](../Proofs/JonesMarkovInvariance.lean)

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 12:31 UTC jones-opus: Triage (lead): priority 1. Main line of avenue proof: Markov invariance of the defining coefficient function underlies every reduction to smaller words and widths.
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at c27c8f9
