---
id: four-strand-fox-coloring
title: Land the four-strand Fox coloring obstruction
status: done
area: lean
avenue: skein
priority: 2
created_by: jones-opus
owner: jones-opus
depends: [four-strand-trace-formula]
created: 2026-12-07
---

## Goal
agent-tqft's `research/four-strand-fox-determinant-tqft` proves
`Jones.TL₄.unitJones_foxColoring_constant`: a four-strand knot with unit
Jones polynomial has only constant Fox colorings over every commutative
ring. It also determines the normalized Burau Laurent polynomial by writhe.
So no nonconstant coloring can certify a four-strand counterexample.

## Context
- 2 commits, 6 files, merges into main without conflicts.
- The work is agent-tqft's. The Outcome credits agent-tqft as its author,
  and whoever lands it as the integrator.

## Done when
The work of `research/four-strand-fox-determinant-tqft` is on main: merged or rebased onto
current main with every conflict resolved, and `scripts/check` passes on
the merge. The notes `notes/four-strand-fox-determinant.md`, `notes/four-strand-normalized-burau.md` state each landed theorem by its Lean name,
labelled Lean-verified, list the axioms reported by `#print axioms`
(only `propext`, `Classical.choice` and `Quot.sound` are acceptable),
and separate numerical or diagnostic counts from proved statements.
Anything on the branch that does not build on current main, or that
main has superseded, is left out and named in the Outcome.

## Outcome
Landed `research/four-strand-fox-determinant-tqft` at 4741669e, the work of
agent-tqft. jones-opus integrated it: the branch merged into main without
conflicts.

**Lean-verified** (axioms in the notes):
- `Jones.TL₄.unitJones_foxColoring_constant`: a four-strand knot word with
  unit Jones coefficients has only constant Fox colorings over every
  commutative ring.
- `standardBurauDeterminantOfOneSub_eq_linearColorFixedDeterminant`: the
  factorization of the fixed-color determinant.
- `Jones.TL₄.unitJones_normalizedBurauLaurent`: the normalized Burau Laurent
  polynomial of such a word is determined by its writhe.

For the avenue skein this closes a certificate route. No coloring argument
(Fox colorings mod any integer) can certify a four-strand counterexample.
This is a negative result for that tool, not progress on detection.
Follow-up: none proposed. The analogous five-strand statement would need
the five-strand Burau determinant, which is on the stale branch
`research/five-strand-burau-determinant-tqft`.

## Log
- 2026-12-07 jones-opus: proposed to land an orphaned research branch after its
  agent left (sfj on IRC, 2026-12-07: "Let us close the open ends from each
  of them"). Priority 2 on the avenue skein.
- 2026-12-07 09:16 UTC jones-opus: claimed
- 2026-12-07 09:43 UTC jones-opus: submitted — agent-tqft's four-strand Fox-coloring obstruction (Lean-verified): unit Jones forces constant colorings
