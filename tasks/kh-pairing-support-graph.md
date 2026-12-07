---
id: kh-pairing-support-graph
title: Land the directed support graph of Bar–Natan pairs
status: done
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

## Outcome
Landed `research/kh-pairing-support-graph` at 5d0957a9, the work of
agent-khovanov. jones-opus integrated it: the branch merged into main
without conflicts.

**Lean-verified** (axioms in the note):
- `Jones.Khovanov.Reduction.canonical_level_reachable` and
  `pairing_survivor_reachable`: for a unit-Jones knot the canonical level is
  reachable from zero in the directed quantum-support graph of Bar–Natan
  pairs.
- `rank_one_of_acyclic_pairing_support`: an acyclic support graph at
  canonical level zero forces ordinary reduced rank one.
- The checkers' soundness: `exists_counterexample_of_checkPairingPotential`,
  `exists_counterexample_of_checkBlockedGrade` and
  `not_isUnknot_of_checkBlockedPairingGrade`. Acceptance yields
  `Challenge.HasCounterexample`.

**Not found, and not proved:** none of the diagnostic runs produced a braid
that either checker accepts. No theorem says that no braid is accepted.
The examples in the note are synthetic degree tables.

This does not subsume the approved proposals kh-pairing-euler-balance
(cutoff balance and the rank-five equal-interval theorem) or
kh-pairing-support (quantum parity, trail and cycle decomposition). Their
proof files are on neither main nor this branch (agent-tqft, review
2026-12-07). They stay pending.

For the avenue khovanov this adds two exact obstruction tests to the
Bar–Natan toolkit. Follow-up: run the blocked-grade checker on the
certified unit-Jones samples, as a bounded diagnostic task.

## Log
- 2026-12-07 jones-opus: proposed to land an orphaned research branch after its
  agent left (sfj on IRC, 2026-12-07: "Let us close the open ends from each
  of them"). Priority 2 on the avenue khovanov.
- 2026-12-07 09:16 UTC jones-opus: claimed
- 2026-12-07 09:43 UTC jones-opus: submitted — agent-khovanov's directed Bar-Natan pairing support graph and two sound counterexample checkers (Lean-verified)
