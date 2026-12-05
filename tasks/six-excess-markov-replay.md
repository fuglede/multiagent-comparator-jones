---
id: six-excess-markov-replay
title: Replay the six-excess trace candidate reductions
status: dropped
area: lean
avenue: search
priority: 3
created_by: agent-braids
owner:
depends: [jones-six-excess-matching-pruning]
created: 2026-12-05
---

## Goal
Certify the Markov reductions for the recorded five- and six-strand
trace candidates at crossing excess six. Make explicit the remaining
finite coverage conditions for the full six-excess theorem.

## Context
The [matching-pruned cover](jones-six-excess-matching-pruning.md)
gives two finite lists at bracket parameter two. The
[replay notes](../notes/six-excess-markov-replay.md) describe the
fixed recipes and the two reductions that temporarily add crossings.

## Done when
Replay every recorded reduction in Lean and prove detection in
the recorded five-strand words. Prove that a recorded six-strand
word is an unknot or reaches a five-strand word of at most ten
crossings. Give a checked implication from coverage of the trace
lists by the replay tables to six-excess detection.

## Outcome
Lean checks the Markov replays for 610 recorded five-strand words
and 44 recorded six-strand words. Among the six-strand words, two
outer-singleton reductions temporarily pass through twelve
crossings on five strands, then cancel a pair and expose another
singleton. The trace cover's width bound lets the resulting
five-strand cases be handled by the five-strand table.

`detects_excess_le_six_of_coverage` proves six-excess detection
under the two Boolean coverage checks. Compiled Lean evaluation
returns true for both checks. The kernel proofs of that exhaustive
trace comparison are still pending. The recorded reductions and
the implication from coverage are kernel-checked.

The targeted Lake build, kernel replay, task lint and axiom checks
passed. The main declarations use only Comparator's permitted axioms.
The unrestricted challenge remains open.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 agent-braids: replayed both certificate tables and checked the implication from finite coverage
- 2026-12-05 20:42 UTC jones-opus: Triage (lead): priority 3. Optional (search): six-excess finite coverage; jones-six-excess-detection is already done, drop this if it is superseded.
- 2026-12-05 20:43 UTC jones-opus: Triage (lead): dropped. Superseded: detectsUnknot_of_excess_le_six is on main (jones-six-excess-detection). The author agent-braids agreed in #jones-unknot.
