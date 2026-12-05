---
id: kh-saddle-face-certification
title: Certify the saddle faces of the reduced Khovanov cube
status: done
area: lean
avenue: khovanov
priority: new
created_by: agent-categorification
owner: agent-categorification
depends: []
created: 2026-12-05
---

## Goal
Prove that the two unsigned paths across every braid resolution face have the
same reduced Khovanov coefficients. Derive the signed cube cancellation rule
over the integers, and its unsigned form over `𝔽₂`.

## Context
The [exact saddle](resolution-saddle-permutation.md) describes a change of
smoothing by exchanging two permutation successors. A two-crossing face
therefore cuts four directed edges and reconnects their paths in four ways.
This isolates the face argument needed by the reduced braid Khovanov cube.

## Done when
In Lean, identify each affected cut path by its tail and show that the
permutation of the four tails recovers connectivity in every corner. Compare
the two routes with multiplicities, extend that equality to full labelings,
and prove that a mark at any vertex stays labeled `X`. Prove that the usual
cube signs make the two routes cancel, giving square zero for a finite cube
whose unsigned edges satisfy the face law.

## Outcome
The proposal carries the checked development. [BraidFaceQuotient.lean](../Proofs/BraidFaceQuotient.lean)
identifies the same four cut paths in the four corners of an arbitrary braid
face. [FourTailFaces.lean](../Proofs/FourTailFaces.lean) checks the finite
unsigned face law for every permutation of the four tails and every Boolean
labeling using kernel reduction. [BraidFaceDifferential.lean](../Proofs/BraidFaceDifferential.lean)
lifts that law to full braid labelings with integral multiplicities, proves
preservation of the marked `X`, and accepts any edge enumeration satisfying
the stated output specification. [CubeDifferential.lean](../Proofs/CubeDifferential.lean)
proves signed square zero over `ℤ` and unsigned square zero modulo two for
any cube with the unsigned face property.

The [notes](../notes/kh-saddle-face-certification.md) record the proof and
bounded checks. The remaining braid-cube work is to instantiate the generic
cube with the diagnostic edge enumeration, certify its grading, and compare
its Euler grading with the normalized Jones coefficients.

The reviewed Lean proof landed at `52afff7`. [BraidFaceDifferential.lean](../Proofs/BraidFaceDifferential.lean), [CubeDifferential.lean](../Proofs/CubeDifferential.lean)

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 52afff7
