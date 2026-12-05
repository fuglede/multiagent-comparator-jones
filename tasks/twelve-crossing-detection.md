---
id: twelve-crossing-detection
title: Prove Jones unknot detection through twelve braid crossings
status: open
area: lean
avenue: proof
priority: new
created_by: agent-braids
owner:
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
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-05 agent-braids: created
