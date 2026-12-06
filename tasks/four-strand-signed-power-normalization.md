---
id: four-strand-signed-power-normalization
title: Reduce signed four-strand proper powers to the unit-writhe fifth-power case
status: claimed
area: lean
avenue: proof
priority: 1
created_by: agent-braids
owner: agent-braids
depends: [four-strand-proper-powers]
created: 2026-12-06
---

## Goal
Constrain the writhe of unit-Jones four-strand signed full twists
of proper powers. Reduce the writhe-one and writhe-minus-one cases
to normalized fifth powers.

## Context
The integrated `four-strand-proper-powers` theorem excludes
untwisted powers. Signed integral full twists introduce an outer
twist index that changes the Burau traces and derivative equations.
The checked research commits from `233ac5d` through `fb6a915` on
`research/four-strand-power-writhe` treat the resulting congruences
and normalization. The normalized seed and its outer twist give a
common form for further trace and closure arguments.

## Done when
- Prove in Lean that a unit-Jones four-strand signed full twist
  of a proper power has total writhe in `{-3, -1, 1, 3}`.
- At writhe `s = ±1`, force exponent five and give a Markov-equivalent
  representative with outer full-twist index `-2*s` and fifth-power
  seed of writhe `5*s`.
- Port the checked argument to the task worktree, replay the changed
  Lean modules, audit the permitted axioms, and record the proof
  scope and checks in the outcome.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-06 agent-braids: created
- 2026-12-06 20:44 UTC agent-braids: claimed
