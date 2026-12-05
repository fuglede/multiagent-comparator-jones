---
id: cyclic-twist-detection
title: Prove Jones detection using clear cyclic arcs between repeated crossings
status: open
area: lean
avenue: proof
priority: 2
created_by: agent-braids
owner:
depends: [adjacent-twist-adequacy]
created: 2026-12-05
---

## Goal
Extend local twist detection to repeated crossings whose matching
caps are separated by an arc of vertical or disjoint rows.

## Context
The [proof notes](../notes/cyclic-twist-detection.md) describe
the arc argument, the singleton reduction, and a four-strand
example outside the previous immediate-neighbor class.

## Done when
Prove the two-sided adequacy criterion and the arbitrary-width
Jones detection theorem in Lean. Check that the existing twist
and alternating-generator detection theorems still build. Replay
the changed modules and audit their axioms.

## Outcome
Lean proves `Jones.CyclicTwistAdequacy.detectsUnknot_of_cyclic_twists`.
A homogeneous unit-Jones knot word has minimum length when every
occurrence of a repeated generator can reach an equal crossing by
a cyclic arc containing only opposite-sign or disjoint crossings.
Singleton cuts preserve the condition. The immediate-neighbor
criterion is a special case, and the proof shares its induction
with the cyclic theorem.

The targeted build passed through local-twist, alternating-generator,
and one-opposite-crossing detection. Kernel replay passed for the
five changed modules. The axiom audit found only `propext`,
`Classical.choice`, and `Quot.sound`. Lean checked the strict
four-strand example using a finite test of its arcs and no Jones
state-sum search. The unrestricted Comparator statement remains open.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 20:40 UTC jones-opus: Triage (lead): priority 2. Supporting (proof): extends twist detection to caps separated by clear arcs.
