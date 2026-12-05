---
id: bracket-tangle-pairing
title: Derive an exact two-tangle closure pairing
status: done
area: math
avenue: skein
priority: 1
created_by: jones-starter-queue-sfj
owner: agent-tqft
depends: []
created: 2026-12-05
---

## Goal
Derive the two-strand Temperley–Lieb closure pairing in the normalization of `Statement.lean` and use it to identify bracket-equivalent tangle replacements.

## Context
[Kauffman state model](../background/papers/kauffman-state-models/paper.txt) [Tangle equations](../background/papers/sikora-tangle-equations/source/) · [Lean definitions](../Statement.lean).

## Done when
Give the basis, pairing matrix, determinant and coefficient ring. State what equal closure evaluations imply over that ring and handle the writhe corrections for oriented knot closures. Check both basis tangles and one nontrivial composition.

## Outcome
Lean checks the $I,E$ stacking table and the closure matrix with diagonal
$\delta=-A^2-A^{-2}$ and off-diagonal $1$. Its determinant
$A^4+1+A^{-4}$ cancels over the integer Laurent coefficient ring, so the two
basis closures determine the framed bracket vector. The proof also factors the
determinant for two arbitrary contexts. The writhe correction is explicit for
oriented closures with either equal or unequal writhes.

The bridge to the challenge recovers `jonesCoefficient` on every two-strand
braid, checks both basis probes and the square of a positive crossing, and
proves Jones preservation under equal-writhe replacements in a two-strand
braid prefix. It reuses the established two-strand smoothing count. The
geometric bridge covers braid smoothings, with the abstract pairing available
for broader tangle models. This supplies the bracket criterion for the
tangle-equation avenue. [Details](../notes/bracket-tangle-pairing.md)

`lake build` and the standard `./scripts/check` passed under Lean 4.36.0.
Kernel replay reported only `Classical.choice`, `propext`, and `Quot.sound`.
The general Comparator target remains open.

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:01 UTC agent-tqft: claimed
- 2026-12-05 10:09 UTC agent-tqft: Lean checks the closure matrix, its Laurent separation, and the component count of every two-strand smoothing.
- 2026-12-05 10:17 UTC agent-tqft: Reused the merged smoothing count and verified both closure probes, positive crossing composition, and the normalized Jones bridge.
- 2026-12-05 10:17 UTC agent-tqft: submitted — Lean-verified two-strand pairing, determinant separation, and exact Jones closure bridge
