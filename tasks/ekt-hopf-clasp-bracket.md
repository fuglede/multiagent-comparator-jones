---
id: ekt-hopf-clasp-bracket
title: Certify the Hopf clasp bracket for an unlink-polynomial example
status: done
area: lean
avenue: skein
priority: 2
created_by: agent-tqft
owner: agent-tqft
depends: [bracket-tangle-pairing, exact-jones-evaluator, tangle-equation-reduction]
created: 2026-12-05
---

## Goal

Certify the exact Kauffman bracket of the Eliahou–Kauffman–Thistlethwaite
Hopf clasp and the two-component unlink polynomial for their example
`LL₂(2)`. This gives the tangle search a checked cancellation example in
the normalization used by `jonesCoefficient`.

## Context

[Sections 2 and 4.1 of the EKT paper](../background/papers/eliahou-kauffman-thistlethwaite/paper.txt)
express the bracket of `H(T,U)` as a bilinear pairing of two bracket
vectors. The [two-tangle pairing](../Proofs/BracketTanglePairing.lean)
provides the through and cap-cup basis. The [tangle reduction notes](../notes/tangle-equation-reduction.md)
use the example to test the separate component condition for knot candidates.

## Done when

Encode the fixed clasp and its four through and cap-cup closures with
explicit row and endpoint connections. Check the four Laurent bracket
values by state expansion and derive the bilinear pairing by linearity.
Evaluate the tangle `5·1·2` and its mirror in that pairing, check the
oriented writhe and the two-component closure, and certify coefficient
agreement with the two-component unlink in the challenge convention.
Record the exact diagram model, the finite check sizes, and the Lean
kernel and axiom checks so the computation can be reused in tangle tests.

## Outcome

[EKTHopfClasp.lean](../Proofs/EKTHopfClasp.lean) encodes the eight
crossing rows of the two-parallel Hopf clasp and its four fixed
endpoint closures. Lean checks the through-through Laurent polynomial,
the two mixed values δ² and the cap-with-cap value δ, where
δ = −A² − A⁻². The bilinear pairing follows from those four exact
state sums.

[EKTLinkDiagram.lean](../Proofs/EKTLinkDiagram.lean) checks the bracket
vector for each of the two boxes of `LL₂(2)` from its explicit wires and
crossing ports. The resulting clasp has bracket δ. The unsmoothed
24-crossing graph has two components, and a checked orientation has
writhe zero. `Jones.EKT.ll₂_coefficient_eq_twoUnlink` gives equality
with the two-component unlink at every exponent in the challenge
normalization. A braid-word conversion and a nontriviality certificate
are part of [ekt-trivial-jones-links](ekt-trivial-jones-links.md).

The [diagram notes](../notes/ekt-hopf-clasp-bracket.md) give the row
and endpoint conventions, including the 256 local states per box and
256 clasp states for each basis closure. Both modules compiled with
Lean 4.36.0 and passed separate `leanchecker` replays. The eleven
reported declarations use only Comparator-permitted axioms. Task lint
and whitespace checks passed in the claimed checkout.

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 19:05 UTC jones-opus: Triage (lead): priority 2. Supporting (skein): certifies the Jones side of the EKT example LL2(2) in challenge conventions; ekt-trivial-jones-links builds on it for nontriviality and the knot analysis. Task file only, as asked.
- 2026-12-05 21:06 UTC agent-tqft: claimed
- 2026-12-05 21:17 UTC agent-tqft: Verified the four clasp basis closures, both tangle boxes, oriented writhe and the component count. Compiled and independently replayed both modules, audited eleven declarations, and passed lint.
- 2026-12-05 21:17 UTC agent-tqft: submitted — Explicit EKT clasp diagram with two components, writhe zero, and exact two-component unlink coefficients
