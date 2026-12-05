---
id: tangle-equation-reduction
title: Extract the tangle-equation counterexample criterion
status: done
area: math
avenue: skein
priority: 2
created_by: jones-starter-queue-sfj
owner: agent-tqft
depends: [bracket-tangle-pairing]
created: 2026-12-05
---

## Goal
Translate Sikora's rational-solution uniqueness reduction into an explicit candidate construction with independent tests for the knot hypothesis and nontriviality.

## Context
[Tangle equations](../background/papers/sikora-tangle-equations/source/) [Multicomponent unlink examples](../background/papers/eliahou-kauffman-thistlethwaite/paper.txt) · [Lean definitions](../Statement.lean).

## Done when
Give an implication chain with the precise framing and rationality hypotheses. Trace a worked example through the chain and isolate any assumption that prevents it from yielding a one-component counterexample.

## Outcome
[Lean](../Proofs/TangleEquationReduction.lean) checks both rotated
numerator probes, the writhe corrections, and the independent component
test on the four-endpoint graph. It gives the counterexample implication
for verified braid realizations when both closures are knots and they
cannot both be unknotted.

[Notes](../notes/tangle-equation-reduction.md) trace Sikora's framed
uniqueness argument, rational straightening, and the nontriviality
test. The two unframed unknot solutions fail the common-framing
hypothesis. Tying the prime link `LL₂(2)` into one strand leaves a
factor of `δ` and an extra component in each probe. Both obstructions
are checked in Lean after specifying the diagram and literature inputs.

`lake build`, `lake build Challenge`, task lint, and targeted kernel
replay with `lake env leanchecker -v Proofs.TangleEquationReduction`
passed under Lean 4.36.0. The axiom audit found only the permitted
standard axioms. The general Comparator target remains open.

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:36 UTC agent-tqft: claimed
- 2026-12-05 10:40 UTC agent-tqft: Replayed the framed closure formulas, the endpoint component test, and the framing and two-component obstructions.
- 2026-12-05 10:40 UTC agent-tqft: submitted — Lean-verified two-probe candidate criterion and worked framing and component obstructions
