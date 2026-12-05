# Separated seams and signed passes at crossing excess six

A separated adjacent pair lets the word group into two factors
on one shared strand. Each factor is a knot with unit Jones
polynomial. With at most five gaps, at most six excess crossings,
and every generator repeated, either one factor has one gap or
one factor has two gaps and four crossings. In the latter case,
both factors have at least two gaps and knot parity makes a two-gap
factor's length even. If the total width is five gaps, that factor
has room for only four crossings. If it is four gaps, at least
one two-gap factor has four crossings by the total length bound.

A one-gap factor can be removed by its Artin reduction to one
crossing and the lifted stabilization. For the two-gap doubled
factor, the boundary Artin move reduces the width or forces the
two doubled generators to have constant opposite signs.
The latter factor has a nonzero Jones coefficient at exponent
eight, contradicting factorization into unit polynomials.
Cycling and regrouping at these seams therefore decreases width
without increasing excess. Singleton reductions can be applied
between such steps.
[Width reduction](../Proofs/SixExcessOverlap.lean)

For six strands and eleven crossings, removing the baseline of
two crossings per gap leaves one extra crossing at a generator
(j). At every adjacent pair disjoint from (j), the two
generators alternate once separated orders are excluded. At a
pair containing (j), the projected cyclic word has three
(j)'s and two of its neighbor. If it is not separated, its
cyclic order is alternating except at a single consecutive
(jj) pair. Either member of that pair can be deleted. A
five-letter kernel check proves the claim and keeps track of
the ordinal of the one excluded (j). Both neighbors use the
same ordinal convention, so one of the three occurrences works
for every pair.
[Adjacent trace and deletion](../Proofs/AdjacentTrace.lean)

Cycle the selected crossing to the front. The shorter suffix
has alternating adjacent traces, since alternation is cyclic.
The two-pass commutations on the suffix then give a Markov
equivalence of the original word. The common pass order can be
chosen by inserting each next generator at the front or the
back. The kernel checks the resulting sixteen orders and retains
the sixty-four pairs of a leading index and a common order for
which the unsigned closure has one cycle.
[Six-strand cover](../Proofs/SixStrandTripledGenerator.lean)

The combined reduction leaves five-strand words with no separated
seam or one of the six-strand shapes with arbitrary crossing signs.
The unsigned check is solely a knot permutation test. Exact Jones
evaluation and detection for the surviving signed words are further
steps.
[Combined reduction](../Proofs/SixExcessOverlapReduction.lean)
