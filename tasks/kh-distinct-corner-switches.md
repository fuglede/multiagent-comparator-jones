---
id: kh-distinct-corner-switches
title: Exclude states switching distinct adequate edge classes from the second Jones coefficient
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner:
depends: [kh-corner-state-graph]
created: 2026-12-05
---

## Goal

Identify the states that can contribute to the second reduced Euler
coefficient of a one-sided adequate braid. Prove that switching
crossings in different reduced edge classes gives zero contribution.

## Context

The reduced corner graph gives a conditional detection theorem from the
second-coefficient formula. Its geometric input is the change in circle
count under switches at the crossings of the constant state.
[Proof notes](../notes/kh-distinct-corner-switches.md)

## Done when

Check the one-switch merge criterion in terms of diagonal vertices.
Prove the two-switch loss for distinct edge classes and extend the bound
to any number of further switches. Verify zero label multiplicity at
the second coefficient, for both constant states.

## Outcome

`switch_merges_iff_separate` treats both directions of a saddle. A switch
merges exactly when opposite corners are on separate resolution circles.
The actual pair of state circles can therefore be read from the
representatives used by the reduced graph.

Lean proves that two switches in distinct edge classes merge twice,
including when the classes share a circle. Each further switch can add
at most one circle. Any such state contributes zero to the second
coefficient. Two distinct switches in one parallel class merge and then
split, preserving the original number of circles. When the single-class
circle bound is attained, the corresponding reduced label multiplicity
at the second coefficient is one.

The targeted Lake build, four kernel replays, task lint, and axiom audit
passed on Lean 4.36.0. The main theorems use only `propext`,
`Classical.choice`, and `Quot.sound`. The circle count for larger parallel
selections and the coefficient sum remain to be formalized.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:40 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): second-coefficient contributions at a one-sided adequate corner.
