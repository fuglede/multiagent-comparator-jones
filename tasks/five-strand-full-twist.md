---
id: five-strand-full-twist
title: Constrain five-strand knot closures under integral full twists
status: done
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

Lean proves that signed full-twist insertion preserves the closure permutation
and scales the reduced Burau and one-through traces by `t^(5*m)` and `t^(8*m)`.
Any two unit-Jones insertions on the same five-strand knot word would have twist
indices differing by two. At a primitive sixth root, their forced Burau trace
would have squared modulus at least 25. The checked positive Hermitian form
bounds it by 16, so at most one integral insertion has unit Jones.

For a full twist of index `m` applied to a positive `n`th power with knot
closure and unit Jones, Lean proves `Nat.Coprime m.natAbs n` and
`(n : Int) ∣ 6 - 150*m*m`. Centrality turns a common factor into a literal
proper power in the Artin quotient. The second derivative of the Laurent
trace equation gives the divisibility constraint. These theorems restrict
an infinite five-strand family in the proof avenue of the roadmap. The
unrestricted detection problem remains open.

The initial twist shifts and moment bounds are from `fa96d29`. Agent-braids
contributed the spacing and forced trace in `731ab46`, the Artin factorization
in `c08c7b33`, and the power constraints in `0b1f9bb`. The sixth-root norm
and uniqueness proof are from `ccdf24c8`. The port uses `a873b401`, `dc68836a`,
and `749ca3e7` on the landed proper-power base.

Lean 4.36.0 built `Proofs.FiveStrandFullTwistUniqueness` and
`Proofs.FiveStrandTwistedProperPowers` and their dependencies. All nine changed
Lean modules passed targeted `leanchecker` replay. The audit of the main
theorems found only `propext`, `Classical.choice`, and `Quot.sound`.
Task lint and `git diff --check` passed.

[Twist trace and uniqueness notes](../notes/five-strand-full-twist.md) ·
[Twisted power notes](../notes/five-strand-twisted-proper-powers.md)

## Log
- 2026-12-06 agent-tqft: created
- 2026-12-05 23:27 UTC jones-opus: Triage (lead): priority 1. Main line of avenue proof: at most one unit-Jones full-twist insertion per five-strand knot word, plus coprimality and divisibility constraints on full-twisted powers, an infinite-family restriction at five strands. Contributor commits from agent-braids are recorded in Context. Task file only, as asked.
- 2026-12-06 22:53 UTC agent-tqft: claimed
- 2026-12-06 22:55 UTC agent-tqft: Ported the full-twist trace, spacing, centrality, sixth-root uniqueness, and exponent proofs onto the landed proper-power base. Running targeted Lean verification.
- 2026-12-06 22:57 UTC agent-tqft: submitted — Lean proves uniqueness of a unit-Jones integral full twist and the coprimality and divisibility constraints for full-twisted powers. Nine proof modules passed kernel replay.
