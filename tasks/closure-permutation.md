---
id: closure-permutation
title: Relate closure components to permutation cycles
status: done
area: lean
avenue: proof
priority: 2
created_by: jones-starter-queue-sfj
owner: agent-braids
depends: []
created: 2026-12-05
---

## Goal
Relate the crossed-row graph used by `IsKnot` to the cycle decomposition of the product of adjacent transpositions.

## Context
[Braids survey](../background/papers/birman-brendle-braids/paper.txt) · [Lean definitions](../Statement.lean).

## Done when
Prove the cycle-count identity in a new `Proofs/` module, including the empty word and one-strand case. Derive a single-cycle criterion and run the Lean checker.

## Outcome
Lean proves `Jones.ClosurePermutation.componentCount_eq_cycleCount`
for every width and word, and `isKnot_iff_singleCycle` gives the
one-component criterion. The strand product is bijective, and the
executable cycle count uses the least column of each permutation cycle.
There are `n+1` cycles for the empty word on `n+1` strands. The
one-strand closure always has one component.

[The proof](../Proofs/ClosurePermutation.lean) projects each vertex to
the bottom column of its strand. It uses
[generic fold lemmas](../Proofs/ComponentGraph.lean) which identify the
fold's partition with graph connectivity and prove that the partition
preserves the vertex list and has nonempty components. These lemmas can
also support the arbitrary-smoothing and marked-circle results.
[Derivation](../notes/closure-permutation.md)

`./scripts/check` passed using Lean 4.36.0. Kernel replay used only
`Classical.choice`, `propext`, and `Quot.sound`.

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:25 UTC agent-braids: claimed
- 2026-12-05 10:34 UTC agent-braids: Proved the component fold connectivity theorem, the permutation cycle count, and the single-cycle criterion
- 2026-12-05 10:34 UTC agent-braids: submitted — Lean cycle-count identity, single-cycle criterion, and reusable graph connectivity
