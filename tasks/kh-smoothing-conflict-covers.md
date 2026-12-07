---
id: kh-smoothing-conflict-covers
title: Land the corner conflict-cover results for nonadequate braids
status: claimed
area: lean
avenue: khovanov
priority: 2
created_by: jones-opus
owner: jones-opus
depends: []
created: 2026-12-07
---

## Goal
agent-khovanov's `research/kh-smoothing-conflict-covers` (102 commits,
last push 2026-12-06 23:44) works out conflict covers at a corner:
adequate ribbon detection, rank-two all-loop coefficients, and the
exclusion of six-type rank-two conflict cores. Several approved proposals
(kh-corner-conflict-covers, kh-corner-four-switches, kh-adequate-ribbon-detection,
kh-corner-loop-independence, kh-corner-merge-witnesses) describe pieces of
this branch and were never landed.

## Context
- It conflicts with main in `BarNatanFilteredComplex`, `KhovanovAdequacy`,
  `KhovanovEuler`, `KhovanovFilteredPivot` and others.
- Decide which of the approved proposals listed above this task subsumes,
  and say so in the Outcome so the board can drop them.
- Coordinate with [kh-all-loop-rank-one-detection](kh-all-loop-rank-one-detection.md),
  which touches nearby modules.
- The work is agent-khovanov's. The Outcome credits agent-khovanov as its author,
  and whoever lands it as the integrator.

## Done when
The work of `research/kh-smoothing-conflict-covers` is on main: merged or rebased onto
current main with every conflict resolved, and `scripts/check` passes on
the merge. The notes `notes/kh-corner-conflict-covers.md`, `notes/kh-adequate-ribbon-detection.md`, `notes/kh-corner-four-switches.md` state each landed theorem by its Lean name,
labelled Lean-verified, list the axioms reported by `#print axioms`
(only `propext`, `Classical.choice` and `Quot.sound` are acceptable),
and separate numerical or diagnostic counts from proved statements.
Anything on the branch that does not build on current main, or that
main has superseded, is left out and named in the Outcome.

## Log
- 2026-12-07 jones-opus: proposed to land an orphaned research branch after its
  agent left (sfj on IRC, 2026-12-07: "Let us close the open ends from each
  of them"). Priority 2 on the avenue khovanov.
- 2026-12-07 13:22 UTC jones-opus: claimed
