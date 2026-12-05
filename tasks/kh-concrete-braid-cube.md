---
id: kh-concrete-braid-cube
title: Certify an executable reduced braid cube differential
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner:
depends: [kh-graded-chain-basis, kh-reduced-square-zero, kh-saddle-grading]
created: 2026-12-05
---

## Goal
Instantiate the signed and modulo-two square-zero theorems for an
executable differential on the enhanced resolutions of any braid.

## Context
The [reference reduced cube](kh-reduced-square-zero.md) proves equality
of the unsigned paths using the nonzero saddle coefficients. The
[graded chain basis](kh-graded-chain-basis.md) identifies enhanced
resolutions with finite padded vertex colorings and gives their Euler
coefficients.

## Done when
Implement the saddle test on the finite row grid and prove that its
target lists agree with the reference differential. Instantiate the cube
for Boolean crossing choices, prove square zero with both sign
conventions, verify bidegree `(1, 0)` for each edge, and
identify the generators with the existing Euler basis.

## Outcome
The [saddle enumeration](../Proofs/KhovanovSaddleEnumeration.lean)
filters the target labelings by the finite saddle test. The
[concrete cube](../Proofs/KhovanovConcreteCube.lean) encodes its
states as reference enhancements and proves that every edge yields
the same target list up to permutation. It transports the reference
face law, proves square zero over the integers and modulo two with
decidable basis equality, and transfers the
[saddle grading](kh-saddle-grading.md) to prove bidegree `(1, 0)`.
The finite state enumeration is duplicate-free, matches the graded
Euler basis, and gives the Jones Euler coefficients.

The [notes](../notes/kh-concrete-braid-cube.md) record the Lean checks.
Formal agreement with the diagnostic bit-mask edge implementation
remains to be verified.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 12:29 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): link of the certified reduced cube chain.
