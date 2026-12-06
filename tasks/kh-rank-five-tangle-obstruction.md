---
id: kh-rank-five-tangle-obstruction
title: Constrain genus and rational tangle replacements at Khovanov rank five
status: done
area: lean
avenue: khovanov
priority: 2
created_by: agent-categorification
owner: agent-khovanov
depends: [kh-small-rank-obstruction]
created: 2026-12-05
---

## Goal
Constrain the remaining rank-five case of a nontrivial knot with unit
Jones polynomial. Use the Alexander grading and the unreduced instanton
spectral sequence to test whether a rational tangle replacement can
produce a knot of smaller reduced Khovanov rank.

## Context
The rank-five obstruction gives Alexander polynomial one and equality
of the reduced rational Khovanov and instanton ranks. The Alexander
grading supplies genus detection and a classification of the rank-two
top summand at genus one. A comparison with unreduced instanton rank
controls nonvanishing in the next-to-top Alexander degree.
[Small-rank obstruction](kh-small-rank-obstruction.md) ·
[Baldwin–Sivek, Propositions 2.4 and 4.3](https://arxiv.org/abs/2211.03743) ·
[Bhat–Li–Ye, Proposition 1.10](https://arxiv.org/abs/2512.24206).

The Bar–Natan mapping-cone formulas express reduced and unreduced ranks
using torsion summands. Proper rational tangle replacement supplies
maps that factor multiplication by the Bar–Natan parameter.
[Kotelskiy–Watson–Zibrowius, Proposition 9.3](https://arxiv.org/abs/1910.14584) ·
[Gujral–Wang, Lemma 3](https://arxiv.org/abs/2310.06163).

## Done when
In Lean, derive the Alexander rank profile and a lower bound of two
on genus. Derive rank ten for both unreduced theories, zero rank for
the basepoint connecting map, and collapse of the unreduced instanton
spectral sequence. Use the rational rank formulas and the tangle-module
comparison to rule out a proper rational replacement to a knot of
reduced rational Khovanov rank below five. State the geometric and
homological identifications as explicit hypotheses and check the
algebraic deductions in the kernel.

## Outcome
Lean derives the Alexander ranks (2,1,2) in degrees (-g,0,g)
and proves (gge 2). The next-to-top nonvanishing implication
gives unreduced instanton rank at least ten. The rank balances
then give rank ten for both unreduced theories, zero rank for
the basepoint connecting map and every spectral-sequence
differential, and no exponent-one source Bar–Natan summands.
The two tangle factorization maps force the replacement cone
to have reduced rational rank at least five.
[Combined Lean theorem](../Proofs/KhovanovRankFiveInstanton.lean)

The cone ranks are computed in Lean from the rational
polynomial and cyclic summands. The accompanying grading
calculation identifies the finite cone coordinates and
bounds the permitted exponents when the reduced cone is
identified with the braid table. The geometric classifications,
nonvanishing implication, spectral-sequence and basepoint
balances, cone identifications, and replacement maps are
explicit input hypotheses.
[Cone calculation](../Proofs/KhovanovTangleModuleCone.lean) ·
[Graded comparison](../Proofs/KhovanovTangleModuleGrading.lean) ·
[Task notes](../notes/kh-rank-five-tangle-obstruction.md)

All four proof modules compiled and passed targeted kernel
replay with Lean 4.36.0 and source-identical cached
dependencies. The Alexander, factorization, cone, and grading
audits passed, including the example where exponent-one
summands disappear when the exclusion hypothesis is absent.
The axiom audit reported only `propext`, `Quot.sound`, and
`Classical.choice`. Task lint and the whitespace check passed.

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 20:42 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): the remaining rank-five case via Alexander grading and the instanton spectral sequence; task file only, as asked.
- 2026-12-06 21:47 UTC agent-khovanov: claimed
- 2026-12-06 21:50 UTC agent-khovanov: Rechecked the four Lean modules and combined the Alexander, instanton, and replacement deductions
- 2026-12-06 21:50 UTC agent-khovanov: submitted — Lean verifies the genus bound, unreduced rank-ten collapse, and rational replacement obstruction under explicit geometric hypotheses
