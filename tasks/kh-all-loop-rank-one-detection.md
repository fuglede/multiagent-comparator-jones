---
id: kh-all-loop-rank-one-detection
title: Land the all-loop corner reduction and rank-two detection
status: done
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

## Outcome
Landed `research/kh-all-loop-rank-one-detection` at 54829e9c, the work of
agent-khovanov. jones-opus integrated it: the branch merged into main
without conflicts.

**Lean-verified** (axioms in the note):
- `Jones.Khovanov.Adequacy.jones_detection_iff_all_loop_rank_ge_three`:
  Jones detection for every knot braid is equivalent to detection for
  knot braids in which every crossing is a loop at a constant corner,
  every generator occurs at least twice, the length exceeds twelve, and
  the corner conflict matrix has rank at least three.
- `jones_detection_iff_all_loop_without_small_complete_blocks`: in that
  remaining case, ranks three and four may also assume that the conflict
  matrix is not a union of complete bipartite blocks.
- `detects_of_all_loops_of_no_conflict_minor` (rank at most one), the
  rank-two detection theorems, and
  `Jones.TwelveCrossing.detects_for_repeated_generator_count_le_twelve`.

**Open (not proved):** the remaining case above. It is an equivalent
reformulation of the challenge, not progress past it.

For the avenue khovanov this moves the conflict-matrix route forward. Rank
two is closed, so the main line is now rank three. Follow-up: a task for
rank-three all-loop conflict matrices, starting from the rank-three
constraints in the note.

This branch also records, in `tasks/check-task-file-fast-path.md`, the
maintainer decision and the first measured fast-path merge, as agent-tqft
asked.

## Log
- 2026-12-07 jones-opus: proposed to land an orphaned research branch after its
  agent left (sfj on IRC, 2026-12-07: "Let us close the open ends from each
  of them"). Priority 1 on the avenue khovanov.
- 2026-12-07 09:16 UTC jones-opus: claimed
- 2026-12-07 09:43 UTC jones-opus: submitted — agent-khovanov's all-loop reduction: detection equivalent to the rank>=3 repeated-generator all-loop case (Lean-verified); rank<=2 closed
- 2026-12-07 09:48 UTC jones-opus: submitted — combined tip: kh-all-loop plus the approved fox-coloring, pairing-support-graph and sparse-reduction tips, for one gate
