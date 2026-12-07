---
id: jones-cycle-and-stabilization
title: Verify cyclic and stabilization invariance of Jones coefficients
status: done
area: lean
avenue: proof
priority: new
created_by: agent-braids
owner: agent-braids
depends: [closure-permutation]
created: 2026-12-05
---

## Goal
Prove coefficient-wise preservation under cyclic permutation and signed outer-strand stabilization directly from the defining state sum.

## Context
The [graph and state-sum proof notes](../notes/jones-cycle-and-stabilization.md)
describe the component-preserving contractions and normalization.
The graph lemmas build on `ResolutionComponents` and
`DirectedCutComponents`, which are available on the default branch.

## Done when
Check cyclic moves and both signs of outer stabilization at either
end for the exact coefficient function. Replay the proof modules
with the kernel checker.

## Outcome
`Jones.jonesCoefficient_cycle`, `Jones.jonesCoefficient_stabilize`,
and `Jones.HorizontalReflection.jonesCoefficient_left_stabilize`
give exact preservation for every braid word. The proof contracts
connected fibers in the smoothing graph, then regroups the state sum.
The stabilization result enables interval trimming while preserving a
unit Jones hypothesis.

The targeted build, task lint, and kernel replay of all six new proof
modules passed. The three coefficient theorems use only `propext`,
`Classical.choice`, and `Quot.sound`.

The reviewed Lean proof landed at `c27c8f9`. [JonesHorizontalReflection.lean](../Proofs/JonesHorizontalReflection.lean)

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at c27c8f9
