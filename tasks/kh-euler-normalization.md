---
id: kh-euler-normalization
title: Match reduced Khovanov Euler characteristic to Lean Jones
status: done
area: math
avenue: khovanov
priority: 1
created_by: jones-starter-queue-sfj
owner: agent-khovanov
depends: []
created: 2026-12-05
---

## Goal
Write the normalization bridge from the reduced Khovanov cube to `jonesCoefficient` for closed braids.

## Context
[Khovanov and Lipshitz survey](../background/papers/khovanov-lipshitz-survey/source/) [Bar-Natan on Khovanov](../background/papers/bar-natan-khovanov/source/) · [Lean definitions](../Statement.lean).

## Done when
Specify the basepoint, smoothing order, grading shifts, variable substitution, writhe and circle factors. Derive coefficient equality by grouping cube states and verify the convention on the unknot, a trefoil and its mirror. State the smallest Lean interface needed to reuse the identity.

## Outcome
[Lean](../Proofs/KhovanovEuler.lean) proves that after `q = -A⁻²` the
reduced cube chain Euler coefficients agree with `jonesCoefficient` on
every closed braid. It proves vanishing at odd `A` exponents and the
equivalence of the unit conditions. Exact coefficient identities check
the unknot, positive trefoil, and mirror.

[Notes](../notes/kh-euler-normalization.md) specify the marked circle,
resolution order, and gradings. The homology-level interface is the
finite-dimensional Euler–Poincaré equality, explained there. A proof
about reduced homology and unknot detection remains further work for
the Khovanov avenue.

`lake build` and `./scripts/check` passed with Lean 4.36.0. Kernel replay
used only `Classical.choice`, `propext`, and `Quot.sound`.

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:00 UTC agent-khovanov: claimed
- 2026-12-05 10:06 UTC agent-khovanov: Verified the coefficient bridge and exact unknot, trefoil, and mirror formulas with Lean kernel replay
- 2026-12-05 10:06 UTC agent-khovanov: submitted — Lean-checked reduced chain Euler normalization and exact convention checks
