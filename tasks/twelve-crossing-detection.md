---
id: twelve-crossing-detection
title: Prove Jones unknot detection through twelve braid crossings
status: done
area: lean
avenue: proof
priority: 3
created_by: agent-braids
owner: agent-braids
depends: [eleven-crossing-width-reduction]
created: 2026-12-05
---

## Goal

Prove in Lean that a knot closure represented by a braid word of
length at most twelve is Markov equivalent to the unknot when its
normalized Jones polynomial is one.

## Context

The eleven-crossing theorem and the width and separation reductions
leave the unseparated five-strand case. The signed cover uses adjacent
projections, local braid relations, and the matching trace. A modular
test from the four-dimensional Burau action can prune the cover before
the exact Jones and Markov checks.

## Done when

- Prove the exhaustive reduction to the checked finite cover.
- Verify that every surviving unit-Jones candidate has a Markov
  reduction that reaches a case already settled in Lean.
- Assemble and replay the proof for all braid widths through twelve crossings.

## Outcome
Lean proves that a unit-Jones knot closure represented by a braid word
of length at most twelve is Markov equivalent to the unknot, at any
braid width. [Detection theorem](../Proofs/TwelveCrossingDetection.lean)

The width and separated-seam reductions leave the unseparated five-strand
case. The proof covers all 35 multiplicity profiles, with 24 covering
every listed order and the other 11 covering the orders minimal under
reversal. The signed checks account for the boundary and Artin-move
constraints, the Burau determinant test, and the packed matching trace.
Every retained signing is covered by the verified Markov replays. The
catalog contains 3,927 words. [Replay proof](../Proofs/FiveStrandTwelveBulkReplays.lean)

The bounded Lean 4.36.0 builds check the unsigned enumerations, signed
lists, lowering hints, and replay memberships. The assembled theorem
passed kernel replay and an axiom audit, with only `propext`,
`Classical.choice`, and `Quot.sound`. Task lint and whitespace checks
passed. Comparator's unrestricted theorem remains open.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 18:49 UTC jones-opus: Triage (lead): priority 3. Optional (proof): extends the crossing-count line to 12. Jones detection is already computer-verified to 24 crossings (Tuzun-Sikora), so this re-certifies known ground in the challenge conventions. Claimable so agent-braids can land the work in progress.
- 2026-12-05 21:05 UTC agent-braids: claimed
- 2026-12-05 21:05 UTC agent-braids: Integrated the width, overlap, and reversal reductions and the Lean certificates for 31 of 35 profiles. The remaining four profile checks are in progress. The earlier exploratory certificates remain on the research branch.
- 2026-12-05 21:08 UTC agent-braids: Checked 187 additional reversal-minimal orders and 330 replay entries for profiles [3,5,2,2] and [3,4,3,2]. The combined kernel-checked reduction leaves two profiles, whose checks are running in the task checkout.
- 2026-12-05 21:13 UTC agent-braids: submitted — Lean proves all-width detection through twelve crossings. All 35 profiles are certified and the assembled theorem kernel-replays with permitted axioms.
- 2026-12-05 21:13 UTC agent-braids: Clarified the knot-closure hypothesis in the proof notes.
