# Overlap reduction for the doubled seven-strand family

Consider a split between two neighboring braid generators.
If a cyclic rotation puts every occurrence of the last lower
generator before every occurrence of the first upper generator,
all remaining inversions across the split involve distant generators.
Stable grouping by signed commutations then gives the product of
the two interval words on one shared strand. It preserves the
signed crossings and their multiplicities.
[Overlap partition](../Proofs/OverlapPartition.lean)

An overlapping product is Markov equivalent to the corresponding
singleton-seam word. Its Jones coefficient function is the
convolution of the factors, and a knot overlap has knot factors.
A unit product forces both factors to have monomial Jones
polynomials. The evaluation and first moment at one force each
monomial to equal one.

In a doubled knot word the length is twice the gap count. Knot
parity forces that gap count to be even. In the doubled seven-strand
family a separated interior split therefore has a factor with two
gaps. The signed boundary relation either removes one gap and one
crossing from the original braid or forces constant, opposite signs
on the two generators of this factor. Lean checks the coefficient
at exponent eight on the opposite-sign four-crossing factor and
finds it is nonzero.
[Two-gap obstruction](../Proofs/DoubledOverlapObstruction.lean)

A projection to two neighboring doubled generators has length four,
with each index occurring twice. Its cyclic order is alternating
or admits a separated rotation. Applying the factor argument and
both signed boundary reductions proves that a seven-strand
unit-Jones knot in this family either narrows while preserving
crossing excess or satisfies both remaining constraints. Every
neighboring pair alternates in the cyclic word, and the two
boundary pairs have constant, opposite signs within each pair.
Detection for that remaining class is open.
[Adjacent projection](../Proofs/AdjacentTrace.lean) ·
[Seven-strand reduction](../Proofs/DoubledOverlapObstruction.lean)
