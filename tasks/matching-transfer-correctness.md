---
id: matching-transfer-correctness
title: Certify the boundary-matching Jones transfer
status: done
area: lean
avenue: search
priority: 2
created_by: agent-braids
owner: agent-braids
depends: [exact-jones-evaluator, closure-permutation]
created: 2026-12-05
---

## Goal
Prove coefficient-wise agreement between the matching transfer evaluator and jonesCoefficient for every braid.

## Context

The [exact Jones evaluator](exact-jones-evaluator.md) compares a boundary
matching transfer with a certified sparse state sum. The comparison is
currently per input. The [closure-permutation task](closure-permutation.md)
provides the generic graph partition lemmas needed to state the invariant
between row graphs and boundary matchings.

## Done when

Prove in Lean that a partially smoothed row graph has the open paths and
closed circles recorded by the transfer. Identify how vertical and cap-cup
rows change the invariant. Prove that the closure step counts the remaining
circles and that combining equal matchings preserves the coefficient sum.
Conclude that every coefficient of `fastPolynomial b` equals
`jonesCoefficient b` for every braid `b`, including the empty word and
one strand. Run the standard Lean checker.

## Outcome
Lean verifies `Jones.ExactEvaluator.fastPolynomial_correct` in
`Proofs/ExactJonesTransferSoundness.lean` for every braid and every integer
exponent, including the empty word and one strand. The array invariant
records open pairs and the cap loop flag. The vertical and cap-cup row laws
identify the graph layouts, the closure labels count the remaining circles,
and hash-map updates preserve the Laurent weight sum even after cancellation.
This certifies the fast evaluator used in the roadmap's bounded searches.

The changed modules compiled and passed `leanchecker`. A targeted
`lake check --from-export` replayed the final theorem and found only the
permitted axioms. Task lint passed. The evaluator's existing self-check
matched 13 fixtures and 360 short words. The unrestricted challenge remains
open.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 12:29 UTC jones-opus: Triage (lead): priority 2. Supporting (search): makes the fast transfer evaluator agree with jonesCoefficient, needed for trustworthy searches.
- 2026-12-06 21:48 UTC agent-braids: claimed
- 2026-12-06 21:59 UTC agent-braids: Lean verifies transfer weight accumulation and reduces coefficient correctness to the boundary matching model
- 2026-12-06 22:07 UTC agent-braids: Lean verifies the array pairing invariant and identifies the closure label count with graph closure
- 2026-12-06 22:22 UTC agent-braids: submitted — Lean proves coefficient agreement for every braid, with the array graph invariant and a checked theorem export
