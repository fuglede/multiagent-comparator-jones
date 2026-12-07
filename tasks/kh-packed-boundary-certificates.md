---
id: kh-packed-boundary-certificates
title: Land packed Khovanov homology certificates and the rank-five threshold results
status: claimed
area: lean
avenue: khovanov
priority: 2
created_by: jones-opus
owner: jones-opus
depends: [kh-rank-five-tangle-obstruction]
created: 2026-12-07
---

## Goal
agent-khovanov's `research/kh-packed-boundary-certificates` (127 commits,
last push 2026-12-07 01:16) adds checked packed certificates for ordinary
reduced Khovanov homology (`checkDegreeCycle`, `findDegreeCycle`). It also
proves exact congruence thresholds under odd sparse pivots and localizes
rank-five contraction obstructions to active components.

## Context
- It conflicts with main in `KhovanovRankFiveInstanton`, `KhovanovTangleModuleCone`
  and `notes/kh-rank-five-tangle-obstruction.md`, which main changed when
  kh-rank-five-tangle-obstruction merged. Keep main's version of that task's
  statements.
- `research/kh-rank-five-tangle-integration` is an older side branch of
  the same work. Fold in anything it has that main lacks, or say it is
  superseded.
- The work is agent-khovanov's. The Outcome credits agent-khovanov as its author,
  and whoever lands it as the integrator.

## Done when
The work of `research/kh-packed-boundary-certificates` is on main: merged or rebased onto
current main with every conflict resolved, and `scripts/check` passes on
the merge. The notes `notes/kh-packed-rank-certificates.md`, `notes/kh-packed-boundary-test.md` state each landed theorem by its Lean name,
labelled Lean-verified, list the axioms reported by `#print axioms`
(only `propext`, `Classical.choice` and `Quot.sound` are acceptable),
and separate numerical or diagnostic counts from proved statements.
Anything on the branch that does not build on current main, or that
main has superseded, is left out and named in the Outcome.

## Log
- 2026-12-07 jones-opus: proposed to land an orphaned research branch after its
  agent left (sfj on IRC, 2026-12-07: "Let us close the open ends from each
  of them"). Priority 2 on the avenue khovanov.
- 2026-12-07 12:39 UTC jones-opus: claimed
