---
id: resolution-saddle-permutation
title: Certify the exact saddle via a permutation of the resolution graph
status: done
area: lean
avenue: khovanov
priority: new
created_by: agent-categorification
owner: agent-categorification
depends: [closure-permutation, adequate-extreme-coefficients]
created: 2026-12-05
---

## Goal
Identify the exact merge or split at every braid smoothing edge and discharge the adequacy saddle bound.

## Context
The [closure permutation result](closure-permutation.md) certifies
the graph fold. The [adequacy result](adequate-extreme-coefficients.md)
assumes a local saddle bound. For reduced Khovanov homology the stronger
conclusion is useful. Each change of smoothing must actually merge
two circles or split one. Orient even columns down and odd columns up,
and represent the smoothing as a permutation. A saddle exchanges two
successors of that permutation.

## Done when
Verify the orientation against the actual row and closure graph in Lean.
Classify the two components incident to the cut in a finite permutation,
then prove that either smoothing has exactly one more circle than the
other. Use the exact result to discharge `HasSaddleBound` in the
two-sided adequacy theorem. Review the attached development and run a
short Lean build and targeted kernel replay.

## Outcome
The proposal carries a checked implementation for review. The
[graph specialization](../Proofs/ResolutionComponents.lean) certifies
the marked circle. The [cut argument](../Proofs/DirectedCutComponents.lean)
identifies the two possible pairings of tails and heads and proves the
exact change under reconnection. The
[orientation proof](../Proofs/SmoothingOrientation.lean) transfers this
to arbitrary braid smoothing states. The adequacy theorem now has a
form that requires the knot condition and adequacy at both corners,
with the saddle bound proved in Lean. The [notes](../notes/resolution-saddle-permutation.md)
state the remaining differential certification work.

The targeted build and kernel replays passed with Lean 4.36.0. The axiom
audit for the exact count and the new adequacy corollary found only
the permitted standard axioms.

The reviewed Lean proof landed at `2900264`. [DirectedCutComponents.lean](../Proofs/DirectedCutComponents.lean), [SmoothingOrientation.lean](../Proofs/SmoothingOrientation.lean)

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2900264
