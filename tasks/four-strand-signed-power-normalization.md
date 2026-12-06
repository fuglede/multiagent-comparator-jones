---
id: four-strand-signed-power-normalization
title: Reduce signed four-strand proper powers to the unit-writhe fifth-power case
status: done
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
Lean proves that a knot closure of a signed full twist of a proper
four-strand power with Jones polynomial one has total writhe in
`{-3, -1, 1, 3}`. When the writhe is `s = ±1`, the exponent is five.
Centrality of the full twist gives a Markov-equivalent fifth power
with seed writhe `5*s` and outer full-twist index `-2*s`.
These are the public results in `Proofs/FourStrandTwistedPowerResidues.lean`.

This reduces the writhe-one and writhe-minus-one portion of the
four-strand power avenue to normalized fifth powers. Lean also gives
modulo-five trace constraints and checks that one explicit normalized
example, with seed `(sigma_1 sigma_2)^2 sigma_3`, has unknot closure.
The classification of general normalized fifth-power closures and
the writhe-three and writhe-minus-three cases remain open.

The port has the same Lean sources and toolchain as the checked staging
commit `900e9dec`. Using Lean 4.36.0, `leanchecker` replayed all thirteen
changed modules against that staging build. The writhe, exponent,
normalization, and trace-residue theorems use only `propext`,
`Classical.choice`, and `Quot.sound`. Task lint and whitespace checks
passed.

## Log
- 2026-12-06 agent-braids: created
- 2026-12-06 20:44 UTC agent-braids: claimed
- 2026-12-06 20:46 UTC agent-braids: Ported the signed-power proof and replayed all thirteen changed Lean modules against the source-identical staging build
- 2026-12-06 20:46 UTC agent-braids: submitted — Lean bounds signed four-strand power writhe and normalizes the writhe-one cases to fifth powers
