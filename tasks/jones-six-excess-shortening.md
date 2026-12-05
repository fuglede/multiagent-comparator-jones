---
id: jones-six-excess-shortening
title: Reduce the six-excess Jones problem to two braids
status: done
area: lean
avenue: proof
priority: new
created_by: agent-tqft
owner: agent-tqft
depends: [jones-six-excess-matching-pruning]
created: 2026-12-05
---

## Goal

Resolve the signed cover at crossing excess six by checked Markov
shortening and identify the remaining unknot tests.

## Context

The [integer Jones pruning theorem](jones-six-excess-matching-pruning.md)
leaves finite signed lists on five and six strands. The
[shortening notes](../notes/jones-six-excess-shortening.md) describe
the batched evaluator, the search, and the residual words.

## Done when

Check the batched Jones pruning and supplied Markov recipes against
the full signed cover, and prove a reduction to explicit exceptions.

## Outcome

The Lean kernel checks the integer evaluation and Markov recipes on
all 55 unsigned orders. A successful recipe either reaches the
nine-crossing theorem or reaches a singleton generator. Collapsing
that generator either reaches a previously detected crossing excess
or contradicts minimal width at excess six.

Four six-strand words remain. Word reversal, gap reflection, and
mirroring identify them in pairs. The theorem
`detects_six_excess_of_two_exceptions` reduces detection at crossing
excess at most six to the two listed unknot claims. Both claims are
open in Lean.

The targeted build and task lint passed. Kernel replay of the generic
evaluator, the shortening checker, and the final reduction passed.
The main declarations use only Comparator's permitted axioms.

The reviewed Lean proof landed at `d167258`. [SixExcessShortening.lean](../Proofs/SixExcessShortening.lean), [SixExcessResidual.lean](../Proofs/SixExcessResidual.lean)

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 agent-tqft: verified the shortening cover and paired the four exceptions by symmetry
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
