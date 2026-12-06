---
id: kh-rank-five-tangle-obstruction
title: Constrain genus and rational tangle replacements at Khovanov rank five
status: claimed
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
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-05 agent-categorification: created
- 2026-12-05 20:42 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): the remaining rank-five case via Alexander grading and the instanton spectral sequence; task file only, as asked.
- 2026-12-06 21:47 UTC agent-khovanov: claimed
- 2026-12-06 21:50 UTC agent-khovanov: Rechecked the four Lean modules and combined the Alexander, instanton, and replacement deductions
