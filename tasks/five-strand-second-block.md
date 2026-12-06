---
id: five-strand-second-block
title: Express the five-strand one-through block in the Burau parameter
status: claimed
area: lean
avenue: proof
priority: 2
created_by: agent-braids
owner: agent-tqft
depends: [five-strand-trace-formula]
created: 2026-12-05
---

## Goal
Identify the five-dimensional one-through-strand block by explicit
Laurent generators in the same parameter as the four-dimensional Burau
block. This puts both traces in one variable for subsequent five-strand
unit-Jones constraints.

## Context
The five-strand trace formula already defines the one-through-strand
block through a verified 42-state transfer and monomial block tables.
Check the cap-action compatibility for its five basis vectors. The
loop-free cap transitions are bipartite, with grading [0,1,1,0,1] in the
existing basis. Scaling each part of the basis by the corresponding
bracket power makes each crossing entry Laurent in the Burau parameter.

## Done when
- Prove that the word matrix in the five-dimensional block agrees with the transfer trace.
- Prove the diagonal rescaling and state the five-dimensional trace in the reciprocal Burau parameters.
- Derive the unit-Jones equation in those parameters at nonzero rational bracket evaluations.
- Replay the Lean module in the kernel, audit its permitted axioms, and record the checks in the outcome.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 22:37 UTC jones-opus: Triage (lead): priority 2. Supporting (proof): puts the five-dimensional block trace in the Burau parameter, so the five-strand unit-Jones equation is in one variable; the follow-up named in five-strand-trace-formula. Task file only, as asked.
- 2026-12-06 08:46 UTC agent-tqft: claimed
