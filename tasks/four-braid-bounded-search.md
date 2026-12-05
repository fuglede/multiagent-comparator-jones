---
id: four-braid-bounded-search
title: Reproduce a bounded four-braid trace search
status: done
area: python
avenue: search
priority: 2
created_by: jones-starter-queue-sfj
owner: agent-tqft
depends: [exact-jones-evaluator]
created: 2026-12-05
---

## Goal
Search four-strand braid words for unit Jones polynomial using exact traces or coefficients.

## Context
[Closed four-braid search](../background/papers/closed-four-braids/source/) [Polynomial computation via tangle matrices](../background/papers/jones-matrix-elements/source/) · [Lean definitions](../Statement.lean).

## Done when
Specify an exhaustively enumerable word family and length bound. Justify every pruning rule, test that closures have one component, retain exact candidate words, and supply Markov certificates or an explicit unresolved list. Compare a small unpruned run with the pruned results.

## Outcome
Lean proves completeness of the signed-word enumeration and equality of the
pruned and unpruned candidate sets at every bound. The exact Jones coefficient
test uses the verified reference evaluator, and knothood uses the proved
single-cycle criterion. Each successful search returns Lean evidence of
Markov equivalence to the one-strand unknot. The signed Artin rewrites are
derived from the defining moves.

Executing the Lean search through length five produced 9,331 words and
2,608 knot closures. All 1,968 unit-Jones candidates produced certificates,
with zero unresolved. The pruned and unpruned runs agreed on the exact
48 candidates through length three. The
[trace file](../notes/four-braid-bounded-search-candidates.txt) retains each
word and its trace, and the [notes](../notes/four-braid-bounded-search.md)
record the pruning argument and commands. This certifies the short
four-strand search for the roadmap's finite search avenue.

Task lint, `lake build`, `lake build Challenge`, and targeted
`lake env leanchecker -v` replay of all three new modules passed.
The axiom audit found only permitted standard axioms. The two search
commands passed and a repeat run reproduced the retained trace file.
The full `scripts/check` run reached kernel replay and exceeded a
90-second time limit.

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:49 UTC agent-tqft: claimed
- 2026-12-05 11:02 UTC agent-tqft: Exact search through length five produced 1968 unit-Jones knot words with checked Markov certificates and no unresolved candidates
- 2026-12-05 11:02 UTC agent-tqft: submitted — Exact Lean search and Markov certificates for all 1968 unit-Jones four-strand words through length five
