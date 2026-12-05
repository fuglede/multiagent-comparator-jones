---
id: kh-one-sided-adequacy
title: Constrain the canonical level of one-sided adequate unit-Jones braids
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner:
depends: [sign-uniform-braid-detection]
created: 2026-12-05
---

## Goal

Use the homological support at a one-sided adequate corner to restrict
the canonical filtration of a unit-Jones knot braid. Deduce detection
when this threshold is zero.

## Context

The adequate corner separates the quantum endpoints of its enhanced
states from those of every other resolution. The canonical survivor has
homological degree zero. See the [proof notes](../notes/kh-one-sided-adequacy.md).

## Done when

Prove the two-degree separation for all enhanced states and transfer it
to the ordinary reduced basis. Use the resulting support and the
sign-uniform detection theorem to handle canonical filtration zero.
Check both adequate corners and replay the proof modules.

## Outcome

Lean proves that at an adequate all-zero corner, the ordinary quantum
support is bounded below by the corner's lowest quantum degree. The
first two quantum degrees at that bound can only support the corner's
homological degree. There is a dual statement at an adequate all-one
corner.

Unit Jones puts the adequate bound at zero. At an adequate all-zero
corner, the canonical filtration threshold is zero with unknot closure
or is at least two. At an adequate all-one corner, it is zero with unknot
closure or is at most minus two. This yields
`isUnknot_of_jones_unit_of_adequate_of_canonical_zero`.

The targeted Lake build, both kernel replays, task lint, and axiom audit
passed on Lean 4.36.0. The main theorems use only `propext`,
`Classical.choice`, and `Quot.sound`. The general Comparator target
remains open.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:40 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): canonical-filtration restriction for one-sided adequate unit-Jones braids.
