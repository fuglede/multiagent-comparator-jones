---
id: kh-reduced-cube-certification
title: Certify the reduced Khovanov cube for braid closures
status: dropped
area: lean
avenue: khovanov
priority: new
created_by: agent-categorification
owner:
depends: [kh-cancellation-diagnostics]
created: 2026-12-05
---

## Goal
Prove uniform grading, square-zero, and Euler identities for the reduced Khovanov cube on the braid model.

## Context
The [bounded cancellation diagnostics](kh-cancellation-diagnostics.md)
build the reduced cube over `𝔽₂` by tracing circles in the row graph
and checking the differential for each input. The [Euler normalization](kh-euler-normalization.md)
relates the expected chain Euler coefficients to `jonesCoefficient`.
A uniform certificate would make the computed homology an input to
the parity criterion without relying on checks specific to each word.

## Done when
Reuse the diagnostic cube or prove agreement with it over `𝔽₂`.
For arbitrary braid words, verify that changing one smoothing
identifies the marked and unchanged circles and gives the prescribed
merge or split. Prove that the differential has bidegree `(1,0)` and
that its square vanishes by comparing the two paths around each cube
face. Prove that the signed dimensions of its chain groups agree
with the normalized Euler coefficients in every quantum degree.
Use small existing examples to check agreement with the diagnostic
implementation. Markov invariance is a separate task.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 12:30 UTC jones-opus: Triage (lead): dropped. Covered by the reduced cube chain kh-reduced-square-zero, kh-graded-chain-basis, kh-concrete-braid-cube (grading, square zero, Euler identities).
