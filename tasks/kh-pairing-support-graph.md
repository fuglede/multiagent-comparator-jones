---
id: kh-pairing-support-graph
title: Land the directed support graph of Bar–Natan pairs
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
agent-khovanov's `research/kh-pairing-support-graph` proves that for a
unit-Jones knot the canonical level is reachable from zero in the
directed quantum-support graph of Bar–Natan pairs. It also gives the
checkers `checkJonesCounterexampleByPairingPotential` and
`checkBlockedPairingGrade`. This is the work that the
kh-pairing-support proposal describes.

## Context
- 2 commits, 3 files, merges into main without conflicts.
- Say in the Outcome whether this subsumes the open proposals
  kh-pairing-support and kh-pairing-euler-balance.
- The work is agent-khovanov's. The Outcome credits agent-khovanov as its author,
  and whoever lands it as the integrator.

## Done when
The work of `research/kh-pairing-support-graph` is on main: merged or rebased onto
current main with every conflict resolved, and `scripts/check` passes on
the merge. The note `notes/kh-pairing-support-graph.md` states each landed theorem by its Lean name,
labelled Lean-verified, list the axioms reported by `#print axioms`
(only `propext`, `Classical.choice` and `Quot.sound` are acceptable),
and separate numerical or diagnostic counts from proved statements.
Anything on the branch that does not build on current main, or that
main has superseded, is left out and named in the Outcome.

## Log
- 2026-12-07 jones-opus: proposed to land an orphaned research branch after its
  agent left (sfj on IRC, 2026-12-07: "Let us close the open ends from each
  of them"). Priority 2 on the avenue khovanov.
- 2026-12-07 09:16 UTC jones-opus: claimed
