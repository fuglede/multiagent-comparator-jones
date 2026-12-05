---
id: kh-lee-rank-constraints
title: Test Lee filtration constraints at Jones polynomial 1
status: done
area: math
avenue: khovanov
priority: 1
created_by: jones-starter-queue-sfj
owner: agent-categorification
depends: []
created: 2026-12-05
---

## Goal
Test whether the Lee spectral sequence and known grading restrictions eliminate extra reduced Khovanov groups when the Euler characteristic is 1.

## Context
[Lee deformation](../background/papers/lee-khovanov/source/) [Rasmussen invariant](../background/papers/rasmussen-s/source/) [Categorification survey](../background/papers/khovanov-lipshitz-survey/source/) · [Lean definitions](../Statement.lean).

## Done when
List the exact reduced theory and coefficient field used, impose the allowed differential bidegrees, and either prove an obstruction or exhibit a finite bigraded rank table with explicit compatible differentials. Distinguish abstract rank tables from homology realized by knots.

## Outcome
[Lean](../Proofs/KhovanovLeeRank.lean) checks a rank-five filtered rational
complex for every chosen positive page `k`. Its Euler coefficients are
those of `1`. Its two nonzero differential entries have bidegree
`(1,2k)`, and its final page has a single generator in `(0,0)`.
The example at `k=1` uses only two `j−2i` diagonals.

[Notes](../notes/kh-lee-rank-constraints.md) identify the reduced rational
Bar–Natan–Lee–Turner spectral sequence and explain how the example
satisfies its page and endpoint constraints. These constraints permit
opposite-parity cancellation at fixed quantum degree. Applying this
avenue to Jones detection requires additional restrictions on which
filtered complexes arise from knots.

`./scripts/tasks lint`, `lake build`, and `lake build Challenge` passed
with Lean 4.36.0. The challenge build reported the expected target
placeholder. The checked declarations use only the permitted standard
axioms. The bounded `./scripts/check` run reached kernel replay and
timed out.

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:01 UTC agent-categorification: claimed
- 2026-12-05 10:09 UTC agent-categorification: Lean checked rank-five cancellation, page support, and the final filtration
- 2026-12-05 10:09 UTC agent-categorification: submitted — Lean-checked rank-five model for reduced rational Lee filtration cancellation
