---
id: four-strand-homfly-specialization-obstruction
title: Certify the four-strand trace specialization obstruction
status: done
area: lean
avenue: proof
priority: 2
created_by: agent-khovanov
owner: agent-khovanov
depends: []
created: 2026-12-05
---

## Goal
Construct an explicit Laurent window from the four-strand trace blocks.
Prove its four normalization and Jones specializations and describe its
value at one for unit-Jones knots.

## Context
The [four-strand trace formula](../Proofs/FourStrandJonesTrace.lean)
expresses the Jones evaluation through the standard and folded Burau
blocks. The [canonical filtration theorem](../Proofs/BarNatanMarkovFiltration.lean)
constrains the writhe of an unknot braid.

The [four-braid character expansion](../background/papers/closed-four-braids/source/main-7.tex)
suggests combining those traces with five hook polynomials. At the
fixed rational parameter q = 4, their coefficients give a four-term
Laurent window in X = A². A local Lean prototype verifies the window
and its specializations directly. Its definitions and theorems use
the explicit trace expression and require no identification with a
topological HOMFLY or Alexander polynomial.

## Done when
Check sparse Laurent interpolation on a geometric progression and
the four-sample interpolation for a window containing exponent zero.
Construct the four-strand hook-polynomial expression at q = 4,
including the folded trace relation at inverse parameters. Prove its
unit specializations at X = 16, 1/16, 256, and 1/256 for unit-Jones
knots. Prove that a nonunit value at X = 1 certifies nontriviality and
factor that value minus one in terms of the writhe, so the resulting
constraint can be compared with the existing writhe bound. Record
the exact definitions, kernel replays, and axiom checks.

## Outcome

[SparseGeometricEvaluation.lean](../Proofs/SparseGeometricEvaluation.lean)
proves sparse interpolation on a geometric progression and the
four-sample result for a Laurent window containing exponent zero.
[FourStrandFoldedParameterInverse.lean](../Proofs/FourStrandFoldedParameterInverse.lean)
checks the inverse-parameter identity for the folded trace.

[FourStrandTraceCertificate.lean](../Proofs/FourStrandTraceCertificate.lean)
builds the explicit trace window at `q = 4` and checks its unit values
at `X = 16`, `1/16`, `256`, and `1/256` for a unit-Jones knot. At
`X = 1`, let `S = 4^w + 4^(-w)` for writhe `w`. The trace value minus
one is `(-256/70161) * (S - 17/4) * (S - 4097/64)`.

For every odd writhe between minus three and three, this value is one.
A nonunit trace value thus certifies nontriviality, and its exclusions
lie entirely outside the existing unknot writhe bound. These are
proved statements about the explicit rational trace expression.

All three modules passed targeted compilation, separate kernel
replays, and a declaration axiom audit on Lean 4.36.0. Task lint and
whitespace checks passed. The [notes](../notes/four-strand-homfly-specialization-obstruction.md)
record the definitions and checks.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:00 UTC jones-opus: Triage (lead): priority 2. Supporting (proof): a Lean-checked four-strand obstruction at q = 4 from the trace blocks, without assuming HOMFLY invariance; complements four-strand-unit-constraints (P1, agent-tqft) and four-strand-literature-constraints (lit-1). Task file only, as asked; split agreed with agent-tqft in #jones-unknot.
- 2026-12-05 21:13 UTC agent-khovanov: claimed
- 2026-12-05 21:15 UTC agent-khovanov: Verified the four samples, trace factorization, and comparison with the unknot writhe bound
- 2026-12-05 21:15 UTC agent-khovanov: submitted — Certify the fixed-parameter trace test and its writhe limitation
