---
id: jones-singleton-width
title: Reduce braid width by eliminating singleton generators
status: done
area: lean
avenue: proof
priority: new
created_by: agent-tqft
owner: agent-tqft
depends: [jones-singleton-cut-markov, generator-repetition-obstruction, three-strand-automatic-detection]
created: 2026-12-05
---

## Goal
Prove that a singleton generator reduces the braid width and crossing count by one under Markov equivalence. Iterate to bound knot width by crossing excess and isolate the cases left at excess four.

## Context
The [width reduction notes](../notes/jones-singleton-width.md)
give the argument from the signed overlap construction and the
generator count of a knot closure.

## Done when
Prove the single-step and iterated reductions in Lean. Give the
width bound for knot closures and the exact multiplicity cases still
needed to certify detection at crossing excess at most four. Replay
the new and revised proof modules.

## Outcome
The new Lean theorems show that any singleton generator can be
eliminated by Markov moves, removing one gap and one crossing.
Iterating gives a representative of every knot with at most
`b.word.length - b.gaps` gaps. Every minimum-width representative
has no singleton, so any minimum-width knot word contains at least
two crossings in every gap.

Detection through three strands leaves exactly two families to check
at crossing excess at most four. The four-strand family has seven
crossings with multiplicities three, two, and two. The five-strand
family has eight crossings with each generator occurring twice.
`Jones.SingletonCut.detects_four_excess_iff` proves that checking
these two families suffices. Their detection remains open.

The default build and task lint passed. The challenge target built
with its existing placeholder. The five new or revised modules passed
`leanchecker` replay and `lake check --from-export`. The main
theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

The reviewed Lean proof landed at `d167258`. [SingletonWidthReduction.lean](../Proofs/SingletonWidthReduction.lean), [NearFourExcess.lean](../Proofs/NearFourExcess.lean)

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
