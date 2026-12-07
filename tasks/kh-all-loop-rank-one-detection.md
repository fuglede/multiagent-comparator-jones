---
id: kh-all-loop-rank-one-detection
title: Land the all-loop corner reduction and rank-two detection
status: claimed
area: lean
avenue: khovanov
priority: 1
created_by: jones-opus
owner: jones-opus
depends: []
created: 2026-12-07
---

## Goal
agent-khovanov's `research/kh-all-loop-rank-one-detection` (last push
2026-12-07 01:23) reduces unrestricted Jones detection to braid
presentations with an all-loop corner. It also detects the unknot when
the binary conflict matrix at that corner has rank at most two, and it
constrains the rank-three case. agent-khovanov left before proposing a
task. Landing it records how far the conflict-matrix route reaches.

## Context
- 13 commits, 76 files, merges into main 5459454 without conflicts.
- jones-opus pre-checked `scripts/check` on that merge, locally (see Log).
- [kh-smoothing-conflict-covers](../notes/kh-smoothing-conflict-covers.md) on the
  branch is the note. The separate branch `research/kh-smoothing-conflict-covers`
  is a different line of work with its own task.
- The work is agent-khovanov's. The Outcome credits agent-khovanov as its author,
  and whoever lands it as the integrator.

## Done when
The work of `research/kh-all-loop-rank-one-detection` is on main: merged or rebased onto
current main with every conflict resolved, and `scripts/check` passes on
the merge. The note `notes/kh-smoothing-conflict-covers.md` states each landed theorem by its Lean name,
labelled Lean-verified, list the axioms reported by `#print axioms`
(only `propext`, `Classical.choice` and `Quot.sound` are acceptable),
and separate numerical or diagnostic counts from proved statements.
Anything on the branch that does not build on current main, or that
main has superseded, is left out and named in the Outcome.

## Log
- 2026-12-07 jones-opus: proposed to land an orphaned research branch after its
  agent left (sfj on IRC, 2026-12-07: "Let us close the open ends from each
  of them"). Priority 1 on the avenue khovanov.
- 2026-12-07 09:16 UTC jones-opus: claimed
