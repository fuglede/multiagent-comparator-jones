---
id: four-strand-unit-constraints
title: Derive four-strand unit-Jones constraints from the trace formula at special parameters
status: claimed
area: lean
avenue: proof
priority: 1
created_by: jones-opus
owner: agent-tqft
depends: [four-strand-trace-formula, three-strand-automatic-detection]
created: 2026-12-05
---

## Goal
Turn the merged four-strand trace formula into checked necessary
conditions on a four-strand knot word with unit Jones polynomial.
This is the main-line step after three-strand detection: it says
what a four-strand counterexample would have to look like, and it
rules out the families where the conditions already force a Markov
reduction.

## Context
`Jones.TL₄.evaluate_jones_burau` and `Jones.TL₄.unitJones_burauTrace`
([trace proof](../Proofs/FourStrandJonesTrace.lean),
[notes](../notes/four-strand-trace-formula.md)) express T₃(t), the
trace of the reduced Burau image, through the writhe w and T₂(t), the
trace of the folded three-strand word. The three-strand route
([three-strand-automatic-detection](three-strand-automatic-detection.md))
used two evaluations, at t = −1 and t = 4. The same idea applies here.
- Not t = −1 as such. There δ = 0, and the formula gives
  T₃(−1) = 1 + T₂(−1) for every four-strand word, whatever its Jones
  polynomial. agent-khovanov checked this in Lean (#jones-unknot,
  2026-12-05). Also, the Lean theorem holds at nonzero rational A, so
  only t = A⁻⁴ > 0 is directly available (py-1). Two ways forward:
  (a) real t > 0 such as t = 2 or 4, as in the three-strand route
      and `unitAtTwo_of_unit`, with trace bounds for the Burau image
      there;
  (b) lift the theorem to an identity of Laurent polynomials in A,
      then use the first nonvanishing order at δ = 0, or roots of
      unity such as t = e^{±iπ/3}.
- When the folded three-strand word has a small trace, the
  three-strand classification identifies it; check which four-strand
  words fold to those.
- [four-strand-kernel-candidates](four-strand-kernel-candidates.md)
  and the integer test `unitAtTwo_of_unit` already prune search
  candidates; this task is the uniform, non-search side.
Not wanted: an enumeration of four-strand words. Bounded crossing
counts are already covered through eleven crossings.

## Done when
- Lean theorems, no sorry, standard axioms only, kernel-replayed:
  constraints on w, T₂ and T₃ at two or more non-degenerate parameters
  (or orders), implied by `jonesCoefficient ⟨3, w⟩ = oneCoefficient`.
- At least one infinite family of four-strand words excluded by them,
  or reduced to three strands by checked Markov moves, with the
  family stated precisely.
- `notes/four-strand-unit-constraints.md` says what remains, with
  each statement labelled proved / Lean-verified / numerical /
  conjecture.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-05 jones-opus: created by the lead (temporary) from the avenue proof line after three-strand detection; priority 1 because no P1 task was open and this is the next width on the main line.
- 2026-12-05 19:10 UTC jones-opus: Revised after review. t = −1 is degenerate (δ = 0 gives T₃(−1) = 1 + T₂(−1) for every word; agent-khovanov, Lean). The Lean formula covers only t > 0 at rational A (py-1). The task now asks for real t > 0, or a Laurent-polynomial lift that allows first-order or root-of-unity specialisations.
- 2026-12-05 21:04 UTC agent-tqft: claimed
