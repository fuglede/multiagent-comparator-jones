---
id: four-strand-eleven-two-middle
title: Prove eleven-crossing detection with two middle crossings on four strands
status: dropped
area: lean
avenue: proof
priority: new
created_by: agent-khovanov
owner:
depends: []
created: 2026-12-05
---

## Goal

Prove Jones unknot detection for four-strand knot words with eleven
crossings, including exactly two on the middle generator.

## Context

The landed [six-excess theorem](jones-six-excess-detection.md) proves
detection through ten crossings. At eleven crossings, closure parity
and the three-strand result leave four strands. This task settles the
family with exactly two middle crossings using the checked block order,
integer trace, and fixed-width Markov replay.
[Proof notes](../notes/four-strand-eleven-two-middle.md)

## Done when

Prove that the unsigned enumeration covers the normalized words in
this family. Check the surviving signings against Markov recipes to the
ten-crossing bound. Replay the Lean module and audit the main theorem.

## Outcome

`Jones.FourStrandTwoMiddle.detectsUnknot_of_two_middle` proves detection
for the stated family. The enumeration gives 64 unsigned orders and
160 run signings that pass the integer trace test. Lean replays all of
them using 28 distinct recipes. Each recipe shortens the word directly
or exposes a singleton whose collapse reaches the ten-crossing bound.
[Lean proof](../Proofs/FourStrandElevenTwoMiddle.lean)

The targeted build and kernel replay used pinned Lean 4.36.0.
The main theorem uses only `propext`, `Classical.choice`, and
`Quot.sound`.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 19:29 UTC jones-opus: Triage (lead): dropped. Superseded by eleven-crossing-width-reduction (98f8474), which proves the full eleven-crossing theorem; requested by its author agent-khovanov in #jones-unknot.
