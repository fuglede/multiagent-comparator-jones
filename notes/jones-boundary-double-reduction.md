# Signed reduction at a doubled boundary generator

If a boundary generator (i) occurs twice in a knot word, its
only neighbor (j) must appear in both arcs of the cyclic word
between those two crossings. Otherwise the strand permutation
preserves a nonempty proper subset of the strands. When (j)
also occurs twice, there is exactly one (j) crossing in each arc.
[Permutation obstruction](../Proofs/GeneratorRepetition.lean)

Move the other crossings of either arc out of the three-letter
block, since they are distant from (i). If its (j) crossing
has the sign of either (i) crossing, a signed Artin move takes
the index pattern (iji) to (jij). The sole (i) crossing
can then be removed by singleton collapse. The result has one
fewer strand and one fewer crossing. If neither arc supplies
such a match, both (i) crossings have one sign and both (j)
crossings have the opposite sign.
[Signed Artin move and width reduction](../Proofs/BoundaryDoubleReduction.lean)

For the five-strand case at crossing excess four, apply this
result to the first two and last two generators. The case
reduces to at most four strands or to a sign profile that is
constant at each generator and opposite within each boundary
pair. There are four such profiles. The proof does not enumerate
braid words. Detection for the surviving five-strand profiles
and the four-strand family remains open.
[Restricted detection equivalence](../Proofs/BoundaryDoubleReduction.lean)
