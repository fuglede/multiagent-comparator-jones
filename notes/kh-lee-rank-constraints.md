# Reduced Lee filtration constraints at Jones polynomial 1

This note records the result for [kh-lee-rank-constraints](../tasks/kh-lee-rank-constraints.md).
The [Lean module](../Proofs/KhovanovLeeRank.lean) certifies an abstract rank-five example
for any prescribed positive differential page.

## Reduced rational theory

Use ordinary even Khovanov cohomology over `ℚ` with a marked point. In the braid
model one can mark the closure arc at strand position zero. Take the reduced
Bar–Natan complex over `ℚ[H]` by taking the image of multiplication by `X`
at the marked circle in the Frobenius algebra `ℚ[H,X]/(X(X−H))`.
Here `H` has quantum degree `−2`. Give the labels `1,X` quantum degrees
`+1,−1` and shift the reduced complex by `+1` so its unknot generator
is in bidegree `(0,0)`.

Specializing to `H=0` yields the reduced Khovanov complex. Specializing to
`H=1` with the decreasing quantum filtration yields the reduced
Bar–Natan–Lee–Turner spectral sequence. Over `ℚ` this agrees with the reduced
Lee spectral sequence obtained by specializing the marked-point variable to
`1`. Its first page is reduced Khovanov cohomology, its page `r` differential
has bidegree `(1,2r)`, and its final page for a knot has a single generator
in bidegree `(0,s_ℚ)`, with even `s_ℚ`. The quantum shift `2r` comes from
dividing the lifted differential by `H^r` in the graded complex. See
[Schütz, *A note on the X-torsion order of a knot*, §2.2 and Remark 3.1](https://arxiv.org/html/2412.05156v1)
and [Lewark–Zibrowius, *Rasmussen invariants of Whitehead doubles and other satellites*, §3](https://arxiv.org/abs/2208.13612).

With these conventions the signed rank sum is in the quantum variable
`q`. Substitution `q=−A⁻²` gives the variable used by `jonesCoefficient`.
The rank table below uses only even quantum degrees, so `q=A⁻²` gives
the same coefficients for this table.

## The rank table and differentials

Fix `k ≥ 1`. Each row has dimension one.

| Generator | Homological degree | Quantum degree | Sign in Euler sum |
| --- | ---: | ---: | ---: |
| `s` | 0 | 0 | + |
| `a` | 1 | 2 | − |
| `b` | 2 | 2 + 2k | + |
| `c` | 2 | 2 | + |
| `d` | 3 | 2 + 2k | − |

The Euler characteristic is exactly `1`, with opposite signs in each of
the positive quantum degrees. The filtered differential sends `a` to
`b` and `c` to `d` and vanishes on the other generators. This is the
specialization at `H=1` of two elementary graded free `ℚ[H]` complexes
with differential multiplication by `H^k`, together with a free generator
in `(0,0)`. The specialization at `H=0` has zero differential.

On the first page the five rows all occur. For `1 ≤ r < k` the two arrows
raise the filtration by more than `2r`, so the page differential is zero.
On page `k` both arrows are identities between their one-dimensional
slots. On page `k+1` only the class of `s` remains. The surviving line
enters the decreasing filtration at quantum degree zero.

The Lean proofs check the coefficient identity, all differential entries
and their bidegrees, linearity, square zero, and the final filtration on
homology. They also check page support using the leading coordinates of
the filtered cycles and boundaries. In even quantum degrees a page `r`
cycle in filtration `p` has differential in `p+2r`. The part of the
page denominator arising from earlier boundaries is the differential of
cochains in filtration `p−2(r−1)` whose differential lies in filtration
`p`. The other part of the denominator lies in filtration `p+2` and
vanishes on the leading coordinate. For `k ≥ 1` each displayed bidegree
has a single basis vector. The Lean proofs check that every slot has a
representative through page `k`, that the two sources cease to be cycles
after page `k`, and that the two targets then become boundaries.

## Consequence for the roadmap

Unit Euler characteristic, even quantum support, the permitted page
bidegrees, and a single survivor in `(0,0)` together permit higher initial
rank. Already at `k=1` the example lies on the two diagonals `j−2i=0`
and `j−2i=−2`. Any argument eliminating this cancellation must use a
further property of reduced Khovanov cohomology of knots. The construction
is an abstract filtered complex whose realizability by a knot remains
undetermined.
