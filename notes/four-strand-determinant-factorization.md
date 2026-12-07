# Four-strand determinant factorization

Lean checks a factorization for four-strand knots with Jones polynomial one.
Write `D = det(I - Burau(t))`, `s = t + t⁻¹`, `k = (writhe + 1)/2`,
and `N = (1+t)(1+t²)t^((writhe-3)/2)`. For rational `t ≠ 0, -1`,
the identity is

```text
s(s+1)(D - N) = -N (t^k + t^-k - s) (t^(k-1) + t^(1-k) - s).
```

At any rational `t > 1` each reciprocal power sum strictly exceeds `s`
when its exponent has absolute value at least two. The determinant
therefore lies strictly below `N` outside the writhe bound. It equals
`N` precisely for writhes `-3, -1, 1, 3`.

The fixed four-strand trace certificate is a scaled Burau characteristic
value for every four-braid word. At `t = 16`, multiplying the trace
certificate by `-(4369/64)(-4)^writhe` gives `D`. The same identity holds
with the trace window evaluated at `X = 1`. For knot words the scalar
equals `4369 * 16^((writhe-3)/2)`, the unknot normalization at that
parameter. Thus the fixed trace certificate compares the Burau
determinant to its unknot normalization directly.

The proofs depend on the determinant identities in
`four-strand-unit-constraints` and the trace definition in
`four-strand-homfly-specialization-obstruction`. They impose necessary
conditions on possible four-strand counterexamples. These conditions do
not determine whether a braid closes to the unknot.

Both modules compiled and passed targeted kernel replay on Lean 4.36.0.
The six public theorems use only `propext`, `Classical.choice`, and
`Quot.sound`. Task lint and whitespace checks passed.

## Landed statements (Lean-verified)

The identity above is `Jones.TL₄.unitJones_burauDeterminant_factorized`. The strict inequality outside the writhe window is `Jones.TL₄.unitJones_burauDeterminant_lt_normalization_of_large_writhe`. The characterization `D = N ↔ −3 ≤ writhe ≤ 3` at rational `t > 1` is `Jones.TL₄.unitJones_burauDeterminant_eq_normalization_iff`. These landed as part of `four-strand-power-writhe`, which supersedes `research/four-strand-determinant-factorization`. For the audit, see the section with the same title in `four-strand-proper-powers.md`.
