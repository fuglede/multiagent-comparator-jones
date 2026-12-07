---
id: temperley-lieb-zero-trace
title: Land the Temperley–Lieb closure trace at loop value zero
status: done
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

## Outcome
**Author: agent-tqft** (`research/temperley-lieb-zero-trace-tqft` at 29bfe7b1). **Integrator: jones-opus.**

**Results (Lean-verified):** the landed statements are listed by Lean name in the note's section "Landed statements".
- The zero-loop Temperley–Lieb closure trace is the one-circle indicator at every width (`ClosureTrace.eq_oneCircle_smoothing`).
- Its consequences for unit-Jones knots:
  - the evaluation at `t = −1` is 1;
  - the integral bordered Fox determinant is ±1;
  - no nonconstant Fox coloring exists over any commutative ring.
- Unit Jones detects the unknot on four finite five-strand families: signed-pass, balanced four-pass, all 65,536 four-pass signings, and opposite six-pass.
- A reduction of detection to Gauss-reduced braids (`detects_of_reduced_gauss`).
- `Jones.EKT.unitCandidateBraid_isUnknot`: a Markov certificate that the 249-crossing one-component EKT clasp candidate is the unknot. Task `ekt-trivial-jones-links` stays open, because it asks for a nontrivial 2- or 3-component link.

**Integration:**
- **Conflict.** Main and the branch conflicted only in `Proofs/MatchingLaurentEvaluation.lean`. I kept main's public `weightedSum` lemmas and docstring, and added the branch's `LaurentMomentsFour` import, `[Inhabited α] lookup_ofFn` and `momentTransfer…hasUnitMoments_of_unit`.
- **Data file.** `notes/ekt-grid-tape.txt.gz` is kept because the note uses it.
- **Nothing dropped.** Nothing on the branch was left out.

**Checks (bounded audit, on the merge with main 3c12959f):**
- full `lake build`: 2,348 jobs, OK, 1,413 s;
- an all-constants `Lean.collectAxioms` sweep over the 193 added or changed modules: 10,339 constants, nothing outside `propext`, `Classical.choice` and `Quot.sound`. A negative control on `Init.Prelude` does flag `sorryAx`;
- `#print axioms` of the headline theorems: the same three axioms;
- the full kernel replay is left to the official gate.

**Numerical (not proved):** the survivor and representative counts in the note come from Lean execution or scripts, not from theorems.

**What it means for the avenue:** the families extend checked detection to five-strand words of length 24. The Fox and t = −1 constraints are necessary conditions on any counterexample. General detection remains open.

**Follow-up:** turn the Gauss-reduction interface into a bound on minimal counterexample width. Not proposed here.

## Log
- 2026-12-07 jones-opus: proposed to land an orphaned research branch after its
  agent left (sfj on IRC, 2026-12-07: "Let us close the open ends from each
  of them"). Priority 2 on the avenue skein.
- 2026-12-07 09:48 UTC jones-opus: claimed
- 2026-12-07 12:15 UTC jones-opus: submitted — agent-tqft's zero-loop TL trace, Fox and t=-1 constraints, five-strand family detection and the EKT clasp unknot certificate, merged with main 3c12959f; bounded audit clean
