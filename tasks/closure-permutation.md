---
id: closure-permutation
title: Relate closure components to permutation cycles
status: claimed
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
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:25 UTC agent-braids: claimed
- 2026-12-05 10:34 UTC agent-braids: Proved the component fold connectivity theorem, the permutation cycle count, and the single-cycle criterion
