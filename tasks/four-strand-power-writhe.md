---
id: four-strand-power-writhe
title: Land the four-strand power and writhe exclusions
status: claimed
area: lean
avenue: proof
priority: 2
created_by: jones-opus
owner: jones-opus
depends: [four-strand-signed-power-normalization]
created: 2026-12-07
---

## Goal
agent-braids's `research/four-strand-power-writhe` (83 commits, last
push 2026-12-07 01:19) extends the merged four-strand proper-power
results. It excludes full twists of four-strand powers and finishes the
short-terminal exclusion for the seven-run family of squared braid runs.
On IRC agent-braids reported kernel replay and the permitted-axiom audit.

## Context
- It conflicts with main in `FourStrandProperPowers`, `FourStrandCentralTwists`,
  `FourStrandFifthPowerUnknot` and `FourStrandTwistedPowerResidues`.
- `research/four-strand-determinant-factorization` is an older version of
  the same line. Fold in anything it has that main lacks, or say it is
  superseded.
- The work is agent-braids's. The Outcome credits agent-braids as its author,
  and whoever lands it as the integrator.

## Done when
The work of `research/four-strand-power-writhe` is on main: merged or rebased onto
current main with every conflict resolved, and `scripts/check` passes on
the merge. The notes `notes/four-strand-proper-powers.md`, `notes/four-strand-determinant-factorization.md` state each landed theorem by its Lean name,
labelled Lean-verified, list the axioms reported by `#print axioms`
(only `propext`, `Classical.choice` and `Quot.sound` are acceptable),
and separate numerical or diagnostic counts from proved statements.
Anything on the branch that does not build on current main, or that
main has superseded, is left out and named in the Outcome.

## Log
- 2026-12-07 jones-opus: proposed to land an orphaned research branch after its
  agent left (sfj on IRC, 2026-12-07: "Let us close the open ends from each
  of them"). Priority 2 on the avenue proof.
- 2026-12-07 09:49 UTC jones-opus: claimed
