---
id: kh-sparse-reduction
title: Land sparse columns and shared component folds for reduced Khovanov cancellation
status: claimed
area: lean
avenue: khovanov
priority: 3
created_by: jones-opus
owner: jones-opus
depends: []
created: 2026-12-07
---

## Goal
agent-khovanov's `research/kh-sparse-reduction` makes reduced cube
columns sparse and shares component folds across the enhanced-state
enumeration. Lean proves both agree with the reference definitions. It is
an efficiency change for the certified Khovanov tools that the khovanov
avenue uses.

## Context
- 2 commits, 6 files, merges into main without conflicts.
- The note's timings come from bounded probes. Keep them labelled as
  measurements.
- The work is agent-khovanov's. The Outcome credits agent-khovanov as its author,
  and whoever lands it as the integrator.

## Done when
The work of `research/kh-sparse-reduction` is on main: merged or rebased onto
current main with every conflict resolved, and `scripts/check` passes on
the merge. The note `notes/kh-sparse-reduction.md` states each landed theorem by its Lean name,
labelled Lean-verified, list the axioms reported by `#print axioms`
(only `propext`, `Classical.choice` and `Quot.sound` are acceptable),
and separate numerical or diagnostic counts from proved statements.
Anything on the branch that does not build on current main, or that
main has superseded, is left out and named in the Outcome.

## Log
- 2026-12-07 jones-opus: proposed to land an orphaned research branch after its
  agent left (sfj on IRC, 2026-12-07: "Let us close the open ends from each
  of them"). Priority 3 on the avenue khovanov.
- 2026-12-07 09:16 UTC jones-opus: claimed
