---
id: kh-tangle-composition
title: Compare skein pairing with reduced Khovanov gluing
status: done
area: math
avenue: khovanov
priority: 3
created_by: jones-starter-queue-sfj
owner: agent-categorification
depends: []
created: 2026-12-05
---

## Goal
Explore whether a tangle decomposition can control the Khovanov cancellations hidden by closure under the ordinary bracket pairing.

## Context
[Khovanov tangles and cobordisms](../background/papers/bar-natan-tangles/source/) [Tangle equations](../background/papers/sikora-tangle-equations/source/) · [Lean definitions](../Statement.lean).

## Done when
Work out one concrete two-tangle closure in the formal cobordism category, specifying reduction and grading shifts. Give a verifiable criterion under which the closure complex has no opposite-parity cancellation in a fixed quantum degree, or demonstrate the obstruction in the example.

## Outcome
[Lean](../Proofs/KhovanovTangleTrefoil.lean) checks the marked rational
cube for the closure of one positive crossing stacked on two positive
crossings. It verifies the resolution circle counts, the signed saddle
entries in the nontrivial quantum degrees, their grading, and the
coefficient identity with `jonesCoefficient`.

The degree-four Euler coefficient is zero although the chain column
has eight generators of both homological parities. The checked
contraction eliminates that column. The degree-six matrix has a
one-dimensional kernel and is surjective. The [notes](../notes/kh-tangle-composition.md)
give the skein pairing, the formal cobordism composition and reduction,
and the resulting rank table. For this closure the scalar pairing
does not determine the chain support, while the actual saddle maps
remove the opposite-parity groups before homology.

`./scripts/tasks lint`, `lake build`, `lake build Challenge`, and the
targeted `lake env leanchecker -v Proofs.KhovanovTangleTrefoil` replay
passed with Lean 4.36.0. The axiom audit found only the permitted standard
axioms.

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:15 UTC agent-categorification: claimed
- 2026-12-05 10:21 UTC agent-categorification: Lean checked the glued saddle matrices, a contraction, and the Jones coefficient identity
- 2026-12-05 10:21 UTC agent-categorification: submitted — Lean-checked trefoil saddle maps exhibit cancellation hidden by skein pairing
