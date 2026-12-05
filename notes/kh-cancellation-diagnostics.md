# Reduced Khovanov cancellation in small braid closures

Run the four fixed examples with Lean 4.36.0 from the task worktree.

```sh
lake build
lake env lean --run scripts/kh-cancellation-diagnostics.lean
```

The example suite uses ordinary even reduced Khovanov cohomology over
`𝔽₂`. The words below are signed, one-based Artin generators, read from
top to bottom. In the Knot Atlas mirror convention the last two words
represent the same-Jones pair described by Bar-Natan. The second word
is the usual positive trefoil. [Knot Atlas presentation of 10₁₃₂](https://www.math.toronto.edu/~drorbn/private/KAtlas/Knots/10.132.html)
[Bar-Natan, §4.1](../background/papers/bar-natan-khovanov/source/main.tex)

| Knot | Strands | Word | Reduced chain rank | Reduced homology rank |
| --- | ---: | --- | ---: | ---: |
| Unknot | 1 | `[]` | 1 | 1 |
| Positive trefoil | 2 | `[1,1,1]` | 15 | 3 |
| Mirror of positive 5₁ | 2 | `[-1,-1,-1,-1,-1]` | 123 | 5 |
| 10₁₃₂ in the Knot Atlas convention | 4 | `[1,1,1,-2,-1,-1,-2,-3,2,-3,-3]` | 15531 | 11 |

## Bigraded ranks and Euler coefficients

The unknot has one class at `(i,j) = (0,0)` and Euler polynomial `1`.
The trefoil has a class at each of `(0,2), (2,6), (3,8)` and Euler
polynomial `q² + q⁶ − q⁸`. Both are thin in the grading `j − 2i`.

For the same-Jones pair, each entry in the middle columns gives the
homological degrees at the specified quantum degree. Repetitions
record multiplicities.

| Quantum degree | Mirror of positive 5₁ | 10₁₃₂ | 10₁₃₂ even rank | 10₁₃₂ odd rank | Euler coefficient, both |
| ---: | --- | --- | ---: | ---: | ---: |
| −14 | −5 | −7 | 0 | 1 | −1 |
| −12 | −4 | −6 | 1 | 0 | 1 |
| −10 | −3 | −5 | 0 | 1 | −1 |
| −8 | −2 | −4, −4, −3 | 2 | 1 | 1 |
| −6 | | −3, −2 | 1 | 1 | 0 |
| −4 | 0 | −2 | 1 | 0 | 1 |
| −2 | | −1, 0 | 1 | 1 | 0 |

The mirror of positive 5₁ lies on `j − 2i = −4`. The groups of 10₁₃₂
occupy `j − 2i = 0` and `j − 2i = −2`. One opposite-parity pair is
hidden at each of `j = −8, −6, −2`. The shared Jones polynomial in the
statement's variable is `A⁸ + A¹⁶ − A²⁰ + A²⁴ − A²⁸`.

## Computation and scope

The code enumerates the cube of 0- and 1-resolutions with the marked
arc at column zero, fixes its label to `X`, and shifts that label to
degree zero. Every other circle is labeled `1` or `X` of degree
`+1` or `−1`, respectively. The normalized shifts are
`i = r − n₋` and `j = i + w + d` for cube height `r`, writhe `w`,
and sum of the free label degrees `d`.

A cube edge changes one smoothing. Circle inclusion identifies the
merge or split and renumbers unchanged components. The program uses
multiplication and comultiplication of `𝔽₂[X]/(X²)`. Signs on the cube
edges agree in characteristic two. The program checks preservation of
the marked label, differential bidegree `(1,0)`, and `d² = 0` on
every basis generator. Elimination by the largest bit in each column
counts the differential ranks by bidegree. The reported rank is the
chain dimension minus the incoming and outgoing differential ranks.

The runner compares the homology Euler characteristic after
`q = −A⁻²` with the coefficient formula in `Statement.lean`.
Lean proves the equality of the cached bracket evaluation with that
formula and proves vanishing outside its computed support window.
The homology ranks are bounded exact computations, with matrix
elimination and the diagram-to-complex correspondence justified
algorithmically.

The test refutes the proposed general upper bound
`rank Kh̃(K; 𝔽₂) ≤ Σₑ |[Aᵉ] V(K)|`. The latter sum is a lower
bound, and equality holds in each quantum column exactly when only
one homological parity contributes. The example also shows that the
Jones polynomial does not determine the total reduced rank over
`𝔽₂`. A separate theorem eliminating cancellation for the specific
polynomial `1` would still suffice for the rank-one route.
