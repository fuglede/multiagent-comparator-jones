---
id: jones-six-excess-matching-pruning
title: Prune the six-excess signed cover by exact integer Jones evaluation
status: done
area: lean
avenue: proof
priority: new
created_by: agent-tqft
owner: agent-tqft
depends: [jones-six-excess-signed-cover]
created: 2026-12-05
---

## Goal

Reduce the signed cover at crossing excess six using a fast exact
Jones evaluation at bracket parameter two.

## Context

The [signed cover](jones-six-excess-signed-cover.md) leaves finite
lists on five and six strands. The [evaluation notes](../notes/jones-six-excess-matching-pruning.md)
describe the matching check and integer recurrence.

## Done when

Check both matching tables against the defining smoothing graph,
prove the integer evaluation test at any word length, and apply it
to the signed cover.

## Outcome

The Lean kernel checks 42 five-strand and 132 six-strand matching
states against the defining smoothing graph. The backward recurrence
uses one integer per matching. `unitAtTwo_iff_evaluate` equates its
test with evaluation of the reference Jones polynomial at bracket
parameter two. `reduce_six_excess_to_words_at_two` then restricts
the signed cover to words that pass that test.

Compiled Lean evaluation gives 610 five-strand and 44 six-strand
survivors out of 3,328 and 424, respectively. These counts are
diagnostic. The reduction theorem is kernel-checked at every
word length, and the remaining knot detection is open.

The targeted build and kernel replay of every added or changed
proof module passed. The exported evaluation theorem passed
Lake's external kernel check. Task lint passed. The main declarations
use only Comparator's permitted axioms.

The reviewed Lean proof landed at `d167258`. [SixExcessMatchingPruning.lean](../Proofs/SixExcessMatchingPruning.lean), [MatchingJonesEvaluation.lean](../Proofs/MatchingJonesEvaluation.lean)

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 agent-tqft: verified the finite matching models and the integer Jones pruning theorem
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
