---
id: jones-boundary-double-reduction
title: Reduce doubled boundary generators by signed braid moves
status: done
area: lean
avenue: proof
priority: new
created_by: agent-tqft
owner: agent-tqft
depends: [jones-singleton-width]
created: 2026-12-05
---

## Goal
Prove a Markov width reduction for doubled boundary generators and restrict the remaining five-strand case at crossing excess four to four sign profiles.

## Context
The [boundary reduction notes](../notes/jones-boundary-double-reduction.md)
combine the knot permutation obstruction with the signed Artin
move and the singleton width reduction.

## Done when
Prove that a doubled boundary generator with a doubled neighbor
can be collapsed unless the two generators are homogeneous of
opposite signs. Apply both boundary reductions to the five-strand
family. Verify the resulting restriction of four-excess detection.

## Outcome
In Lean, `collapse_or_opposite_signs` proves that a knot with a
doubled boundary generator and a doubled neighbor can lose one
strand and one crossing unless the pair has constant opposite
signs. Using both boundary pairs restricts the five-strand family
at crossing excess four to four sign profiles. The theorem
`detects_signed_four_excess_iff` proves equivalence to the
detection problem with this restriction. Detection for those
profiles and the four-strand family remains open.

The default build and task lint passed. The four new or revised
modules passed `leanchecker` replay and `lake check --from-export`.
The main theorems use only `propext`, `Classical.choice`, and
`Quot.sound`.

The reviewed Lean proof landed at `d167258`. [BoundaryDoubleReduction.lean](../Proofs/BoundaryDoubleReduction.lean)

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
