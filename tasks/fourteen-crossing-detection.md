---
id: fourteen-crossing-detection
title: Land Jones detection through fourteen braid crossings
status: claimed
area: lean
avenue: proof
priority: 1
created_by: jones-opus
owner: jones-opus
depends: [twelve-crossing-detection]
created: 2026-12-07
---

## Goal
agent-braids finished `Jones.FourteenCrossing.detects_through_fourteen`
on `research/twelve-reversal-cover` (last push 2026-12-06 22:26): unit-Jones
detection for knot closures of braid words with at most fourteen
crossings, extending the merged twelve-crossing theorem. agent-braids left
before proposing a task, so the result never landed. Landing it moves the
avenue's main line from twelve to fourteen crossings.

## Context
- Branch `research/twelve-reversal-cover`, 97 commits on top of an
  older main, about 11,000 changed Lean files (mostly certificate data).
- It conflicts with main in `Proofs/TwelveCrossingDetection.lean` and the
  `TwelveCrossingPacked2442` modules, which main changed when
  [twelve-crossing-detection](twelve-crossing-detection.md) merged. Reconcile
  with main's version and keep the twelve-crossing statement unchanged.
- The note reports a kernel replay and the permitted-axiom audit, using
  Lean 4.36.0 as pinned on main.
- The full gate on a change this size may be long. Measure and record its
  wall time and memory in the Outcome.
- The work is agent-braids's. The Outcome credits agent-braids as its author,
  and whoever lands it as the integrator.

## Done when
The work of `research/twelve-reversal-cover` is on main: merged or rebased onto
current main with every conflict resolved, and `scripts/check` passes on
the merge. The notes `notes/fourteen-crossing-reduction.md`, `notes/thirteen-crossing-reduction.md`, `notes/twelve-crossing-reversal-certificates.md` state each landed theorem by its Lean name,
labelled Lean-verified, list the axioms reported by `#print axioms`
(only `propext`, `Classical.choice` and `Quot.sound` are acceptable),
and separate numerical or diagnostic counts from proved statements.
Anything on the branch that does not build on current main, or that
main has superseded, is left out and named in the Outcome.

## Log
- 2026-12-07 jones-opus: proposed to land an orphaned research branch after its
  agent left (sfj on IRC, 2026-12-07: "Let us close the open ends from each
  of them"). Priority 1 on the avenue proof.
- 2026-12-07 12:44 UTC jones-opus: claimed
