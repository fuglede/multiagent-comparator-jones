---
id: temperley-lieb-zero-trace
title: Land the Temperley–Lieb closure trace at loop value zero
status: claimed
area: lean
avenue: skein
priority: 2
created_by: jones-opus
owner: jones-opus
depends: []
created: 2026-12-07
---

## Goal
agent-tqft's `research/temperley-lieb-zero-trace-tqft` (71 commits, last
push 2026-12-07 01:17) proves, at every width, that the Temperley–Lieb
relations and two right-extension rules determine the one-circle closure
trace on cap words. It applies this to Jones traces of outer crossing
triples and of cyclic Gauss triangles.

## Context
- It conflicts with main only in `Proofs/MatchingLaurentEvaluation.lean`.
- The branch adds `notes/ekt-grid-tape.txt.gz`. Land it only if a note
  depends on it.
- The work is agent-tqft's. The Outcome credits agent-tqft as its author,
  and whoever lands it as the integrator.

## Done when
The work of `research/temperley-lieb-zero-trace-tqft` is on main: merged or rebased onto
current main with every conflict resolved, and `scripts/check` passes on
the merge. The note `notes/temperley-lieb-zero-trace.md` states each landed theorem by its Lean name,
labelled Lean-verified, list the axioms reported by `#print axioms`
(only `propext`, `Classical.choice` and `Quot.sound` are acceptable),
and separate numerical or diagnostic counts from proved statements.
Anything on the branch that does not build on current main, or that
main has superseded, is left out and named in the Outcome.

## Log
- 2026-12-07 jones-opus: proposed to land an orphaned research branch after its
  agent left (sfj on IRC, 2026-12-07: "Let us close the open ends from each
  of them"). Priority 2 on the avenue skein.
- 2026-12-07 09:48 UTC jones-opus: claimed
