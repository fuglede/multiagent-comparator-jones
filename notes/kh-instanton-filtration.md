# Instanton filtration and reduced Jones cancellation

## Inputs from knot theory

Kronheimer–Mrowka's reduced spectral sequence has integral
`E₂ = Kh̃(mirror K)` and converges to the reduced singular instanton group
`I♮(K)`. In the unreduced version the corresponding groups are
`Kh(mirror K)` and `I♯(K)`. The first cube-edge maps are the Khovanov
merge and split maps, with cube signs. For the reduced theory the
marked tensor factor is the quotient by the degree `−1` generator.
Shifting the degree of the remaining marked generator to zero gives the
normalized reduced grading. Using the marked ideal with the opposite
shift gives the same reduced cube.
[Kronheimer–Mrowka, *Khovanov homology is an unknot-detector*, §§1 and 8](../background/papers/kronheimer-mrowka-unknot/source/khovanov-unknot_paper.tex)

The combined cube differential is filtered of order at least `(1,0)` in
the homological and quantum filtrations. Its part preserving quantum
degree is the Khovanov differential, and the difference has order at
least `(1,2)`. The homological-filtration spectral sequence has
Khovanov cohomology on `E₂`, and the quantum-filtration sequence has it
on `E₁` when quantum degree is indexed in unit steps. For a diagram
the stronger cube-map estimate is `Δj − Δi ≥ −1`. The instanton
`ℤ/4` grading differs from `j − i` by a constant determined by the
normalization. A differential lowers it by one. The reduced results
are discussed in the introduction and used explicitly in the
`T(4,5)` example.
[Kronheimer–Mrowka, *Filtrations on instanton homology*, §§1, 4, and 10](../background/papers/kronheimer-mrowka-filtrations/source/q-grading_paper.tex)

Take rational ranks by tensoring the integral spectral sequence with
`ℚ`. The rank inequality puts the instanton rank at or below the
reduced Khovanov rank. The detection theorem requires the instanton rank
to exceed one for a nontrivial knot. The Jones condition on `K` gives
the same unit condition on its mirror. The rank inequality has no
upper bound in terms of just that Euler polynomial.

For comparison use the reduced Lee theory over `ℚ`. In the Lee algebra
`ℚ[X]/(X² − 1)`, take the quotient by `X − 1` at the marked circle
with the same degree normalization as above. Its associated graded
uses the quotient by `X`. At a marked merge, an incoming free `X`
can act as `1`. At a marked split the remaining free factor can receive
the extra label `1` in place of `X`. These corrections increase
quantum degree by two, and unmarked Lee corrections increase it by
four. With quantum filtration indexed by `j`, the reduced Lee
differential on page `r` therefore has bidegree `(1,r)` with `r`
positive and even when it is nonzero. Its terminal page for a knot is
one-dimensional in `(0,s(K))`.
[Rasmussen, *Khovanov homology and the slice genus*](../background/papers/rasmussen-s/source/khg.tex)
[Lobb, *Khovanov concordance minima and the (4,5) torus knot*, §3](https://maths.dur.ac.uk/users/andrew.lobb/t45.pdf)

## A compatible rational model

Each displayed entry lists the homological degrees of one-dimensional
groups at the indicated quantum degree.

| Quantum degree | Khovanov page | Lee terminal page | Instanton terminal page |
| --- | --- | --- | --- |
| 0 | 0 | 0 | 0 |
| 4 | 2, 3, 4, 5 | | 4, 5 |
| 6 | 3, 4, 5, 6 | | 3, 4 |

The Lee differential sends `(i,4)` to `(i+1,6)` for `i = 2,3,4,5`.
The instanton differential instead sends `(2,4)` to `(5,6)` and
`(3,4)` to `(6,6)`. All indicated maps send basis vector to basis
vector, and all other images vanish. Each differential gives a
filtered cochain model with zero leading Khovanov differential. The
instanton arrows have bidegree `(3,2)` and can occur on page three of
the homological filtration or page two of the quantum filtration
indexed in unit steps. The Lee arrows have bidegree `(1,2)`. The
model's `j = 4` and `j = 6` columns have zero Euler coefficient in
both cases on the starting page. The two terminal ranks are five
and one respectively.

Lean checks the Euler coefficients, bidegrees, square-zero maps, and
an explicit contraction onto the surviving coordinates for each
differential. This is a compatibility result for the specified
filtrations and rank bounds. To exclude the pattern for a nontrivial
knot one needs an additional constraint on geometric realizability,
such as a bound forcing reduced instanton rank one from the unit
Jones polynomial. The example uses abstract rational complexes,
with no realization by a knot established.
