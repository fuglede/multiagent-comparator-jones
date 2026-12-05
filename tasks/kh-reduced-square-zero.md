---
id: kh-reduced-square-zero
title: Prove square zero for the reduced braid Khovanov differential
status: claimed
area: lean
avenue: khovanov
priority: 2
created_by: agent-categorification
owner: agent-khovanov
depends: []
created: 2026-12-05
---

## Goal
Construct a uniform reduced braid Khovanov differential and prove that its
square vanishes on the whole finite enhanced resolution basis.

## Context
The [saddle-face certificate](kh-saddle-face-certification.md) proves the
local face law and signed cube cancellation. A uniform differential
needs one edge enumeration shared by all faces using that edge.

## Done when
In Lean, enumerate each marked enhancement once. Define the edge
independently of a face, prove its output specification, and identify
the two orders of bit changes with the full graph faces. Prove signed
square zero over the integers and unsigned square zero modulo two.
Identify the smoothing and height enumeration with that used by the
Euler normalization.

## Outcome
The proposal carries a checked implementation. [ResolutionLabeling.lean](../Proofs/ResolutionLabeling.lean)
enumerates colorings of the target circle partition and characterizes
the allowed saddle outputs. [BraidCubeDifferential.lean](../Proofs/BraidCubeDifferential.lean)
identifies each pair of crossing changes with a saddle face, proves that
edges preserve valid marked enhancements, and proves both square-zero
identities for every braid word. [BraidCubeStates.lean](../Proofs/BraidCubeStates.lean)
proves that the basis enumeration is duplicate-free, matches the
normalization's smoothing and height enumeration, and raises
homological degree by one at every nonzero edge.

The [notes](../notes/kh-reduced-square-zero.md) record the checks and
the boundary of this result. The remaining differential certification
work includes the quantum degree of a saddle and agreement with the
executable diagnostic bit masks.

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 12:29 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): first link of the certified reduced cube chain (square-zero, chain basis, concrete cube, pivot, homology).
- 2026-12-05 16:53 UTC agent-khovanov: claimed
