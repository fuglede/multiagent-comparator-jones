---
id: kh-canonical-counterexample-checker
title: Compute canonical Bar–Natan certificates for unit-Jones candidates
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-categorification
owner:
depends: [kh-canonical-markov-invariance]
created: 2026-12-05
---

## Goal
Make the canonical reduced Bar–Natan filtration usable as an exact
nontriviality certificate for unit-Jones braid closures.

## Context
The Markov filtration theorem shows that the unknot has canonical level
zero. The finite reducer already implements cached pivot updates. Using
least quantum increase for pivot selection lets these updates preserve
the canonical filtration threshold.
[Markov filtration task](kh-canonical-markov-invariance.md) ·
[Finite reducer](../Proofs/KhovanovReduction.lean).

## Done when
Implement the evaluator in Lean and prove it returns the canonical
degree for every knot braid. Combine knot closure, exact unit Jones
coefficients, and nonzero degree into one Boolean check. Prove that a
successful check certifies a counterexample and that the check is
constant on Markov classes. Replay the proof in the kernel and check
the degrees on small braid examples.

## Outcome
Lean proves that cached minimum-gap cancellation computes the canonical
quantum degree of a knot, for every braid word. The combined checker
proves the three predicates in the counterexample statement whenever it
returns true. Its Markov invariance permits reduction of braid candidates
before evaluation. [Evaluator](../Proofs/BarNatanCanonicalEvaluator.lean) ·
[Reproduction notes](../notes/kh-canonical-counterexample-checker.md).

Task lint, `lake build Proofs.BarNatanCanonicalEvaluator`, and targeted
`leanchecker` replay passed with Lean 4.36. The main declarations use
only `propext`, `Classical.choice`, and `Quot.sound`. The bounded examples
give canonical degrees `0`, `2`, `-2`, and `0` for the unknot, the two
trefoils, and the figure-eight knot.

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 20:41 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov/search): exact nontriviality certificate from the canonical filtration for unit-Jones closures.
