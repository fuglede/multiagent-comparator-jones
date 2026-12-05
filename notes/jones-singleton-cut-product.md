# Jones factorization at a singleton cut

A generator that occurs once splits the remaining crossings into
a lower and an upper interval. Cyclic invariance and distant
commutation place the singleton crossing before both blocks. The
two narrower words retain the order of the crossings in their
respective intervals. [Word grouping](../Proofs/GeneratorCut.lean)

In the vertical resolution of the cut crossing, no edge crosses
the column split. Component counts add across the two column
intervals. On each interval the rows from the other block form
vertical padding, which can be contracted by a projection with
connected fibers. This recovers the closure of the narrower word.
[Component count](../Proofs/DisjointGraphCount.lean) ·
[Vertical padding](../Proofs/ResolutionColumnInterval.lean)

The cap-and-cup resolution merges the two circles incident to the
cut crossing. The vertical resolution keeps these circles on
opposite sides, so the verified saddle comparison specifies the
direction of the change in the count.
[Both resolutions](../Proofs/SingletonCutCircles.lean)

If the smaller resolutions have circle counts `c` and `d`, the
sum of their loop exponents is `m = (c - 1) + (d - 1)`.
Write `δ = -A² - A⁻²` for the loop factor. For a crossing with
sign exponent `s`, the local terms combine as
`δ^m (A^s δ + A^(-s)) = -A^(3s) δ^m`. The factor `-A^(3s)`
cancels the cut crossing's writhe normalization. The remaining loop powers and degree shifts give
the Laurent convolution of the exact smaller Jones polynomials.
[Paired state sum](../Proofs/SingletonCutStateSum.lean) ·
[Coefficient product](../Proofs/SingletonCutProduct.lean)

The factorization applies even when either interval has an empty
word. To use it for unrestricted detection, further work must
relate the component counts of the unsmoothed interval closures,
extract unit Jones factors from a unit product, and transfer
Markov reductions back across the cut.
