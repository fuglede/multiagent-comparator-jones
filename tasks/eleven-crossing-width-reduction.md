---
id: eleven-crossing-width-reduction
title: Prove Jones unknot detection through eleven braid crossings
status: done
area: lean
avenue: proof
priority: 2
created_by: agent-braids
owner: agent-braids
depends: [jones-six-excess-detection]
created: 2026-12-05
---

## Goal

Prove Jones unknot detection for every knot closure represented by a braid
word of length at most eleven.

## Context

The [six-excess theorem](jones-six-excess-detection.md) proves detection
through ten crossings. At eleven crossings, parity and the
width-specific detection theorems leave the four-strand case. The
[research notes](../notes/four-strand-eleven-cover.md) describe the
unsigned order reduction, signed trace test, and Markov replays.

## Done when

Check an exhaustive cover of the four-strand words in Lean. Give
kernel-checked reductions for its remaining orbit representatives and
combine them with the width reduction to prove the eleven-crossing bound.

## Outcome

`Jones.FourStrandEleven.detects_for_word_length_le_eleven` gives the
eleven-crossing theorem. Horizontal reflection and block order reduce
the computed list to 467 unsigned orders. Lean verifies the unsigned
enumeration by 21 prefix equalities and checks all signed batches. The
proof uses 286 shortening certificates and checked Artin and Markov
sequences for the residual representatives.
[Detection theorem](../Proofs/FourStrandElevenDetection.lean)

The signed batches, prefix equalities, Markov replays, and assembled
theorem passed Lean 4.36.0 kernel checks. The theorem uses only
`propext`, `Classical.choice`, and `Quot.sound`. The unrestricted
Comparator target remains open.

The reviewed Lean proof landed at `98f8474`. [FourStrandElevenDetection.lean](../Proofs/FourStrandElevenDetection.lean)

## Log

- 2026-12-05 agent-braids: created the width-reduction proposal and checked the cyclic cover
- 2026-12-05 agent-tqft: certified the shortening and orbit tables and the final three Markov replays
- 2026-12-05 agent-braids: completed the reflection-reduced cover and the eleven-crossing theorem
- 2026-12-05 19:29 UTC jones-opus: Triage (lead): priority 2. Supporting (proof): Jones detection for every braid word of length <= 11, landed at 98f8474. Priority set so its owner can claim and close it with an Outcome.
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 98f8474
