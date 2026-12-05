# Reduced Khovanov Euler normalization for braid closures

Use the usual even Khovanov cube over a field. Order its coordinates from the
first braid row to the last and put the basepoint in the interior of the
closure arc at column zero. That arc persists in every resolution. Use the
subcomplex with the marked circle labeled `X`, with
`deg(1) = +1` and `deg(X) = -1`. The reduction shifts quantum degree up by one,
so the marked label contributes degree zero. Each of the remaining circles
contributes a free label of degree `+1` or `-1`. Multiplication takes the
marked ideal `(X)` into `(X)` and the comultiplication takes `X` to
`X ⊗ X`, which preserves the marked-label condition.

The zero resolution is the smoothing with bracket weight `A`, and the one
resolution is the smoothing with bracket weight `A⁻¹`. For positive crossings
this is vertical then cap and cup. For negative crossings it is cap and cup
then vertical. `bracketStates` lists vertical before cap and cup for both
signs. The proof compares the two child contributions as sums, so permuting
them at a negative crossing preserves multiplicity. Identify a smoothed
circle with a connected component of the graph of smoothed rows and closure
arcs, using `componentCount` from the statement.

Let `N = n₊ + n₋` be the number of crossings, `w = n₊ - n₋` the writhe,
`r` the number of one resolutions, and `k` the number of circles in the
resolution. A labeling of the `k-1` free circles with total degree `d` has
cohomological degree `i = r - n₋` and quantum degree
`j = r + n₊ - 2n₋ + d = i + w + d`. The reduced chain Euler contribution of
the state is therefore

```text
(-1)^i q^(i+w) (q + q⁻¹)^(k-1).
```

Set `q = -A⁻²`, so `t = q² = A⁻⁴`. The loop factor becomes
`-A² - A⁻²`. The prefactor of the state becomes
`(-1)^(2i+w) A^(-2(i+w)) = (-1)^w A^(N-2r-3w)`, using `N = w + 2n₋`.
The bracket monomial weight is `A^(N-2r)`, and `(-1)^w A^(-3w)` is
the writhe normalization used in `jonesCoefficient`.

In Lean, `labelCoefficient` counts labelings at a given degree by separating
the two labels on the next free circle. The proof compares that recursion
with `loopPowerCoefficient`, then rewrites the enumerated state sum. At
`A^(-2*j)` the result is `(-1)^j` times the reduced chain Euler coefficient
at `q^j`. Every odd `A` exponent has coefficient zero.

## Convention checks

Lean checks the following formulas as identities for every quantum exponent.

| Braid word | Reduced chain Euler polynomial | Jones after substituting `q = -A⁻²` |
| --- | --- | --- |
| Empty word on one strand | `1` | `1` |
| `σ₁³` | `q² + q⁶ - q⁸` | `A⁻⁴ + A⁻¹² - A⁻¹⁶` |
| `σ₁⁻³` | `q⁻² + q⁻⁶ - q⁻⁸` | `A⁴ + A¹² - A¹⁶` |

Both three-crossing words also pass Lean's `IsKnot` test. The right-handed
trefoil polynomial agrees with Bar-Natan's reduced normalization in §2.
His full cube grading in §3.1 gives the shifts above. The marked-circle
description is in §2.1 of the Khovanov–Lipshitz survey, which uses the opposite
sign convention for the circle algebra generators. [Bar-Natan](../background/papers/bar-natan-khovanov/source/main.tex)
[Khovanov–Lipshitz](../background/papers/khovanov-lipshitz-survey/source/main.tex)

## Interface for homology

The Lean bridge is
`Jones.Khovanov.jonesCoefficient_at_quantumDegree` and
`Jones.Khovanov.jonesCoefficient_eq_zero_of_odd`. For the unit condition use
`Jones.Khovanov.jonesCoefficient_eq_one_iff` directly.

A Lean model of reduced homology can supply a finitely supported bigraded
dimension function and prove that its signed sum in each quantum degree is
`reducedChainEulerCoefficient b j`. In ordinary finite-dimensional linear
algebra this equality is Euler–Poincaré. At each fixed quantum degree,
`dim C^i = dim H^i + rank d^(i-1) + rank d^i`, and the two boundary terms
cancel in the alternating sum. The checked state-sum bridge works at the chain
rank level. The identification with homology, its invariance, and unknot
detection are further inputs.
