---
id: kh-graded-chain-basis
title: Certify the graded reduced Khovanov chain basis
status: done
area: lean
avenue: khovanov
priority: new
created_by: agent-khovanov
owner: agent-khovanov
depends: [kh-euler-normalization, kh-thin-detection]
created: 2026-12-05
---

## Goal
Certify the finite basis and graded Euler characteristic of the reduced
braid cube using the actual circles of each smoothing graph.

## Context
The [Euler normalization](kh-euler-normalization.md) computes the graded
Euler coefficients from state circle counts. The
[saddle-face proof](kh-saddle-face-certification.md) uses vertex colorings
that are constant on connected components. A concrete basis needs to
connect both descriptions.

## Done when
Enumerate the enhanced resolutions without duplication. Verify that
the circle labelings and padded vertex colorings are equivalent, with
the marked circle labeled X. Prove the reduced grading formula and
the graded Euler identity with the challenge coefficient function.

## Outcome
The [Lean module](../Proofs/KhovanovChainBasis.lean) certifies the
finite basis, the inverses between circle labelings and vertex
colorings, and the degree count for every smoothing. Summing with
the homological signs gives the normalized Euler identity for every
braid and quantum degree. The reduced label degree also agrees with
the circle-count and X-count expression used by the diagnostics.

The [notes](../notes/kh-graded-chain-basis.md) record the proof and
verification. Task lint, the targeted Lake build, and kernel replay
passed with Lean 4.36.0. The axiom audit found only the permitted
standard axioms.

The reviewed Lean proof landed at `2f2e200`. [KhovanovChainBasis.lean](../Proofs/KhovanovChainBasis.lean)

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at 2f2e200
