# Reduced Khovanov gluing for a trefoil closure

Split the positive two-strand word `σ₁³` after the first crossing into the
tangles `T = σ₁` and `S = σ₁²`. Use the planar operation that stacks
`T` over `S` and closes matching endpoints. Put the marked point on the
closure arc at strand position zero. The [Lean model](../Proofs/KhovanovTangleTrefoil.lean)
checks that this braid closes to one component.

## Skein pairing and formal cube

Write `I` for the two vertical arcs, `E` for cap and cup, and
`δ = −A² − A⁻²`. Stacking two copies of `E` creates one interior circle
and leaves `E` at the boundary. Closure with the reduced loop convention
evaluates `I` to `δ` and `E` to `1`. The two tangles have brackets
`AI + A⁻¹E` and `A²I + (2 + A⁻²δ)E`. Their closure therefore gives
`A³δ + 3A + 3A⁻¹δ + A⁻³δ²` before writhe normalization.

In the formal cobordism category a positive crossing has `I` in cube
height zero and `E` in height one, with a saddle as differential.
Compose the one-crossing cube with the two-crossing cube and then close.
The edge at crossing `k` carries the sign `(−1)^m`, where `m` counts
one resolutions at preceding crossings. In particular, the second
tangle's differential acquires a minus sign when the first tangle is
in height one. This is the totalization rule for the planar composition.
[Bar-Natan, *Khovanov's homology for tangles and cobordisms*, §5](https://arxiv.org/abs/math/0410495)

Apply the ordinary even rational Frobenius algebra `ℚ[X]/(X²)`. Mark the
circle containing the specified arc by `X`, with quantum degree `−1`,
and shift the reduced complex by `+1`. Free circles carry `1` or `X)
in degrees `+1` and `−1`. Since all three crossings are positive, the
cohomological degree is the height `i` and the quantum degree is
`i + 3` plus the sum of the free label degrees. In height zero there
are two circles. At positive height `i` there is one marked circle
and `i−1` free circles between consecutive cap-and-cup resolutions.

The edge from height zero merges the marked circle and the free circle.
Each edge leaving height one splits the marked circle and produces a
free circle labeled `X`. At height two, changing the middle bit of
`101` splits its internal circle. For `110` and `011` the last
and first bits respectively split the marked circle, creating an
internal circle after or before the existing internal circle. These
saddles use `m(X,1)=X`, `m(X,X)=0`, `Δ(X)=X⊗X` and
`Δ(1)=1⊗X+X⊗1`. The Lean matrix implements these local maps and the
cube signs and checks that every nonzero entry raises `i` by one
and preserves quantum degree.

## Cancellation in the closure

The finite rank tables use columns indexed by cohomological degree.

| Quantum degree | Chain ranks at i = 0, 1, 2, 3 | Homology ranks at i = 0, 1, 2, 3 |
| --- | --- | --- |
| 2 | 1, 0, 0, 0 | 1, 0, 0, 0 |
| 4 | 1, 3, 3, 1 | 0, 0, 0, 0 |
| 6 | 0, 0, 3, 2 | 0, 0, 1, 0 |
| 8 | 0, 0, 0, 1 | 0, 0, 0, 1 |

In quantum degree four every cube vertex contributes one basis vector
and every edge has coefficient equal to its cube sign. Reversing the
first-coordinate edge gives the contracting homotopy. The Euler
coefficient is zero even though the chain groups have dimension eight
and both homological parities occur.

In quantum degree six, order the sources by `110,101,011` and the
targets by `(1,X),(X,1)`. The differential is

```text
[ 1  -1   0 ]
[ 0  -1   1 ].
```

The two split types give the first and third columns and the signed
internal split gives the middle column. Its image is the target and
its kernel is the line of constant coordinates. The other two quantum
degrees each have just one generator.

Lean checks the labeled state counts, matrix entries in the two
nontrivial quantum degrees, the contraction, the degree-six kernel and
surjectivity, and the identity with `jonesCoefficient` after
`q = −A⁻²`. The Euler polynomial is `q² + q⁶ − q⁸`. This example shows
that the skein pairing can hide an entire quantum column of the glued
chain complex. In this example the saddle maps eliminate the
opposite-parity groups before homology. A general support criterion
would need information about the glued differential or the resulting
homology.
