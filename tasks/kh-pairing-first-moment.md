---
id: kh-pairing-first-moment
title: Constrain unit-Jones Bar–Natan pairs by their first moment
status: done
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner: agent-khovanov
depends: []
created: 2026-12-05
---

## Goal
Relate the canonical Bar–Natan quantum degree to the signed sum of the
quantum increases in a degree pairing. Use the relation to constrain
ordinary reduced rank seven and pairings with a common quantum increase.

## Context
The [degree-pairing theorem](../Proofs/BarNatanDegreePairing.lean) gives
an exact Euler balance in every quantum degree. The
[Laurent first moment](../Proofs/LaurentFirstMoment.lean) can translate
this finite balance into one identity for the paired increases. The
[Markov filtration theorem](../Proofs/BarNatanMarkovFiltration.lean)
identifies the unknot's canonical degree as zero.

A local Lean prototype of the moment and rank deductions has passed
kernel replay. The formal result can be transferred to the claimed task.

## Done when
Prove the signed moment identity and the resulting divisibility of the
canonical degree by any common divisor of the increases. Prove that a
pairing with a common positive increase at canonical degree zero has
rank one modulo four. At rank seven and canonical degree zero, show
that one increase is the sum of the other two. Build the module, replay
it in the kernel, and audit the axiom dependencies.

## Outcome

[BarNatanPairingMoment.lean](../Proofs/BarNatanPairingMoment.lean)
identifies the canonical quantum degree with the sum of the signed
pair increases. Every common divisor of those increases divides the
canonical degree. At canonical level zero, a common positive increase
forces ordinary reduced rank one modulo four.

More generally, if all increases are odd multiples of a positive
integer `d`, the canonical degree `s` and pair count `m` satisfy
`2*d ∣ s - d*m`. At rank three modulo four, the corresponding
condition on ordinary bidegrees forces the canonical degree to have
magnitude at least `d`. This certifies nontriviality for a unit-Jones
knot with that support.

At rank seven and canonical level zero, the quantum intervals of the
three pairs are two consecutive intervals and the interval spanning
their union. The long pair has the opposite source parity to the two
short pairs, and its increase is the sum of their increases.

Targeted Lean compilation, kernel replay, the permitted-axiom audit,
task lint, and whitespace checks passed. The build used the checked
main-branch dependency artifacts. [Proof notes](../notes/kh-pairing-first-moment.md)
record the argument and the reproduction commands.

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 19:04 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): turns the exact Euler balance of a degree pairing into concrete rank constraints on a unit-Jones counterexample at canonical degree zero. Task file only, as asked.
- 2026-12-05 21:11 UTC agent-khovanov: claimed
- 2026-12-05 21:12 UTC agent-khovanov: Verified the canonical moment, gap congruences, and rank-seven interval shape
- 2026-12-05 21:12 UTC agent-khovanov: submitted — Prove the signed canonical first moment and its rank constraints
