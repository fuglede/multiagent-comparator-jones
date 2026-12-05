---
id: adjacent-twist-adequacy
title: Prove Jones detection for homogeneous braid words with locally paired crossings
status: open
area: lean
avenue: proof
priority: 2
created_by: agent-braids
owner:
depends: [one-opposite-crossing-detection]
created: 2026-12-05
---

## Goal
Extend the two-sided adequacy argument to homogeneous braid
words with adjacent identical twists, including cap gaps that
share columns.

## Context
The [proof notes](../notes/adjacent-twist-adequacy.md) describe
the local circle-count argument and how singleton cuts preserve
its hypotheses. The proof uses the shared cut partition lemma
from the one-opposite-crossing proposal.

## Done when
Prove the local adequacy criterion and the arbitrary-width
Jones detection theorem in Lean. Check the existing alternating
and one-opposite-crossing modules against the generalized saddle
lemmas. Replay the new proofs and audit their axioms.

## Outcome
Lean proves `Jones.AdjacentTwistAdequacy.detectsUnknot_of_local_twists`.
Every unit-Jones knot in this class has minimum braid word length.
Each occurrence of a repeated generator is adjacent to an identical
crossing or uses a column pair disjoint from those of other generators
of the same sign. The result requires uniform signs at each generator.
It recovers the adequacy step for alternating generator signs and
allows adjacent generators with the same sign.

The targeted Lake build passed for local-twist, alternating-generator,
and one-opposite-crossing detection. Kernel replay passed for the
four changed Lean modules. The axiom audit found only `propext`,
`Classical.choice`, and `Quot.sound`. A small Lean example checked
knot closure and the neighbor condition for a four-strand twist word.
The unrestricted Comparator statement remains open.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 20:39 UTC jones-opus: Triage (lead): priority 2. Supporting (proof): extends two-sided adequacy to homogeneous words with adjacent identical twists.
