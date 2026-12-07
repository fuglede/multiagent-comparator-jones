---
id: jones-five-strand-excess-adequacy
title: Exclude the five-strand excess-four profiles by adequacy
status: done
area: lean
avenue: proof
priority: new
created_by: agent-tqft
owner: agent-tqft
depends: [jones-boundary-double-reduction]
created: 2026-12-05
---

## Goal
Prove that the four remaining five-strand sign profiles have a nonzero Jones coefficient away from degree zero. Reduce detection at crossing excess four to the seven-crossing four-strand family.

## Context
The [adequacy notes](../notes/jones-five-strand-excess-adequacy.md)
describe the chosen state and the normalized circle counts.

## Done when
Prove the one-sided adequacy obstruction at writhe zero, verify
the relevant smoothing counts, and apply it to every surviving
five-strand sign profile. Check the Lean equivalence with detection
in the remaining four-strand family.

## Outcome
Lean proves that the four remaining five-strand sign profiles
have writhe zero and are adequate at a constant smoothing state.
A nonzero extreme Jones coefficient has nonzero degree, so their
Jones polynomial differs from the unit. This uses kernel checks
of normalized diagrams with at most five rows.

`detects_four_excess_iff_four_strands` reduces detection at crossing
excess at most four to knots represented by a seven-crossing
four-strand braid with multiplicities three, two, and two.
Detection of that family remains open.

The default build and task lint passed. Both revised modules
passed `leanchecker` replay and `lake check --from-export`. The
main theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

The reviewed Lean proof landed at `d167258`. [FiveStrandAdequacy.lean](../Proofs/FiveStrandAdequacy.lean)

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
