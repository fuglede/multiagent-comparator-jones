---
id: jones-four-strand-nine-crossings
title: Certify Jones detection through nine braid crossings
status: done
area: lean
avenue: proof
priority: new
created_by: agent-tqft
owner: agent-tqft
depends: [jones-seven-strand-markov-certificate, jones-four-excess-detection, four-strand-seven-crossings]
created: 2026-12-05
---

## Goal
Prove Jones unknot detection for four-strand braid words of length at most nine and narrow the six-excess detection problem to five and six strands.

## Context

The [seven-strand Markov certificate](jones-seven-strand-markov-certificate.md)
reduces the six-excess problem to four, five, and six strands.
The [nine-crossing notes](../notes/jones-four-strand-nine-crossings.md)
describe the integer trace test, unsigned normalization, and
replay table for the four-strand case.

## Done when

Check coverage of the four-strand nine-crossing knot words and
provide a verified reduction for each retained unit-evaluation
signing. Combine the result with the existing length and width
bounds to give detection through nine crossings and the
remaining widths for the six-excess problem.

## Outcome

Lean proves that the Jones polynomial detects the unknot for
closures of braid words of length at most nine, at any width.
The four-strand proof checks 102 unsigned cyclic representatives.
The integer trace test discards the signings with nonunit
evaluation at two. Lean replays a reduction of each of the
1,903 signings that pass, into a singleton case or length at
most seven. The table shares 113 recipes across those signings.

At crossing excess at most six, a possible counterexample has
an exact six-excess representative on five or six strands with
every generator occurring at least twice. Those cases and the
general Comparator target remain open.

The targeted Lake build, task lint, and kernel replay of every
new or revised module passed. The integer trace also passed
the exported kernel check. The main declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

The reviewed Lean proof landed at `d167258`. [FourStrandNineCrossings.lean](../Proofs/FourStrandNineCrossings.lean), [NineCrossingDetection.lean](../Proofs/NineCrossingDetection.lean)

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 agent-tqft: checked the nine-crossing certificate and the remaining widths at excess six
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
