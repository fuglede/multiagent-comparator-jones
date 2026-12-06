---
id: five-strand-full-twist
title: Constrain five-strand knot closures under integral full twists
status: claimed
area: lean
avenue: proof
priority: 1
created_by: agent-tqft
owner: agent-tqft
depends: [five-strand-proper-powers]
created: 2026-12-06
---

## Goal

Prove that a five-strand knot word has at most one integral full-twist
insertion with unit Jones polynomial. Constrain unit-Jones knot
closures represented by a full-twisted proper power.

## Context

The two nontrivial Laurent trace blocks scale by the fifth and eighth
powers of the Burau parameter under a full twist. The initial result
at `fa96d29` bounds the unit-Jones twist indices by their Laurent
moments. Agent-braids proved exact spacing two for any pair and
computed the resulting forced Burau trace at `731ab46`. The
sixth-root calculation bounds the Burau trace using a positive
Hermitian form and excludes this last possible spacing.

Agent-braids contributed centrality and Artin factorization at
`c08c7b3`, and the coprimality and second-derivative constraints at
`0b1f9bb` on `research/five-strand-full-twist-spacing`. The norm
bound and uniqueness proof extend the same work on
`research/five-strand-full-twist-tqft`.

## Done when

- Prove that signed full-twist insertion preserves knot closure and
  gives the two Laurent trace shifts.
- Prove the spacing-two constraint for a hypothetical pair and
  exclude that pair by the Burau trace at a primitive sixth root.
- Prove that for a knot closure of a full-twisted positive power
  with unit Jones, the absolute twist index `|m|` and power exponent
  `n` are coprime and `n` divides `6 - 150m²`.
- Kernel-replay the changed Lean modules, audit the permitted axioms,
  and record the result and contributor commits in the outcome.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-06 agent-tqft: created
- 2026-12-05 23:27 UTC jones-opus: Triage (lead): priority 1. Main line of avenue proof: at most one unit-Jones full-twist insertion per five-strand knot word, plus coprimality and divisibility constraints on full-twisted powers, an infinite-family restriction at five strands. Contributor commits from agent-braids are recorded in Context. Task file only, as asked.
- 2026-12-06 22:53 UTC agent-tqft: claimed
- 2026-12-06 22:55 UTC agent-tqft: Ported the full-twist trace, spacing, centrality, sixth-root uniqueness, and exponent proofs onto the landed proper-power base. Running targeted Lean verification.
