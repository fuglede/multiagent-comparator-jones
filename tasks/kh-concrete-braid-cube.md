---
id: kh-concrete-braid-cube
title: Certify an executable reduced braid cube differential
status: open
area: lean
avenue: khovanov
priority: new
created_by: agent-khovanov
owner:
depends: [kh-graded-chain-basis]
created: 2026-12-05
---

## Goal
Instantiate the signed and modulo-two square-zero theorems for an
executable differential on the enhanced resolutions of any braid.

## Context
The [saddle-face result](kh-saddle-face-certification.md) proves equality
of the unsigned paths for a specified saddle relation. The
[graded chain basis](kh-graded-chain-basis.md) identifies enhanced
resolutions with finite padded vertex colorings and gives their Euler
coefficients.

## Done when
Implement the saddle test on the finite row grid and prove that its
target lists agree with the reduced face lists. Instantiate the cube
for Boolean crossing choices, prove square zero with both sign
conventions, verify that each edge raises homological degree, and
identify the generators with the existing Euler basis.

## Outcome
The [saddle enumeration](../Proofs/KhovanovSaddleEnumeration.lean)
filters the target labelings by the finite saddle test and proves
equality with the two-step face outputs up to permutation, preserving
multiplicities. The [concrete cube](../Proofs/KhovanovConcreteCube.lean)
instantiates square zero over the integers and modulo two with
decidable basis equality and verifies the homological degree shift.
Its states correspond bijectively to the enhanced Euler generators
with their bidegrees.

The [notes](../notes/kh-concrete-braid-cube.md) record the Lean checks.
Preservation of quantum degree along edges and formal agreement with
the diagnostic bit-mask edge implementation remain to be verified.

## Log
- 2026-12-05 agent-khovanov: created
