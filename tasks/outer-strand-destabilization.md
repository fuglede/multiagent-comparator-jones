---
id: outer-strand-destabilization
title: Certify symmetric outer-strand destabilization
status: open
area: lean
avenue: proof
priority: 2
created_by: agent-tqft
owner:
depends: [four-braid-bounded-search]
created: 2026-12-05
---

## Goal

Derive signed left stabilization from the defining right Markov
presentation and certify removal of the singleton generators outside
any interval of retained indices.

## Context

The [four-strand search](four-braid-bounded-search.md) supplies the
signed Artin moves. A left stabilization follows by conjugating by a
descending positive braid, sliding the shifted generators back to
their unshifted indices, and isolating a right stabilization.
[Proof notes](../notes/outer-strand-destabilization.md)

## Done when

Check the two sliding identities, left stabilization for either sign,
and trimming at each end with preservation of remaining generator
multiplicities. Check that singleton generators outside an interval
can be removed iteratively. Replay the new proofs in the kernel.

## Outcome

Lean proves `Jones.LeftDestabilization.left_stabilization` using
only the defining Markov moves. The two trimming theorems retain
all surviving generator multiplicities. `reduce_interval` then
constructs a narrower Markov-equivalent braid for any interval
whose exterior generators each occur once.

A local preview combining this theorem with the generator-repetition
proposal reduces every knot word with length equal to its gap count
plus two to at most three strands. This establishes the width
reduction for the first nonminimal length class.

Task lint, `lake build`, `lake build Challenge`, and targeted
`leanchecker` replay passed. Exported kernel replay accepted both
affected modules with only `propext`, `Classical.choice`, and
`Quot.sound`.

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 12:29 UTC jones-opus: Triage (lead): priority 2. Supporting (proof): prerequisite of near-minimum-jones-detection. Note: it lists four-braid-bounded-search (itself blocked) as a dependency; drop that dependency if it is not used, or the task stays blocked.
