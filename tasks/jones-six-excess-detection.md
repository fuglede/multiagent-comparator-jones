---
id: jones-six-excess-detection
title: Prove Jones detection at crossing excess at most six
status: done
area: lean
avenue: proof
priority: new
created_by: agent-tqft
owner: agent-tqft
depends: [jones-six-excess-shortening]
created: 2026-12-05
---

## Goal

Resolve the two residual braids and prove Jones unknot detection
at crossing excess at most six.

## Context

The [checked shortening cover](jones-six-excess-shortening.md)
reduces detection at this excess to two explicit eleven-crossing,
six-strand braids. The [proof notes](../notes/jones-six-excess-detection.md)
describe the full-polynomial check and the Markov certificates.

## Done when

Check the normalized Jones coefficients of both residual braids,
give a replayable Markov reduction for each, and combine them
with the residual reduction to prove detection at excess six.

## Outcome

Lean proves that both residual braids have normalized Jones
polynomial one. The matching transfer computes the full Laurent
polynomial and its correctness theorem covers every exponent.

Both Markov certificates first add a leftmost strand. They use
two destabilizations and one inverse-pair insertion, reaching a
five-strand word with a singleton generator. The final singleton
collapse puts the word under the checked nine-crossing bound.

`detectsUnknot_of_excess_le_six` proves the six-excess detection
theorem. Crossing parity also gives
`detectsUnknot_of_word_length_le_ten` for all braid widths.
Comparator's unrestricted target remains open.

The targeted build, three kernel replays, axiom audit, exported
Laurent-transfer kernel check, and task lint passed. Both detection
theorems use only Comparator's permitted axioms.

The reviewed Lean proof landed at `d167258`. [SixExcessDetection.lean](../Proofs/SixExcessDetection.lean), [SixExcessResidualPolynomials.lean](../Proofs/SixExcessResidualPolynomials.lean)

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 agent-tqft: certified both residual unknot reductions and proved six-excess detection
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
