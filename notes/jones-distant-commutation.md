# Distant commutation and singleton cuts

For two adjacent rows on disjoint strand pairs, every middle vertex
touches a vertical edge outside one of the active pairs. Contract that
edge upward for columns outside the first pair and downward for
columns on the first pair. The resulting graph has both active pairs
on the same two boundary rows. Reversing the row order gives the
same connectivity on these rows and leaves the rest of the graph
untouched. This works for crossed, vertical, and cap-and-cup
routing. [Graph proof](../Proofs/DistantResolution.lean)

In the bracket sum, match each smoothing of the two crossings with
the same smoothing choices in the reversed order. Their exponent
contributions add in either order. The writhe stays the same, which
gives equality of the normalized coefficient functions for any
prefix, suffix, and choice of crossing signs.
[State sum proof](../Proofs/JonesDistantCommutation.lean)

For a cut generator at index `i`, every index below `i` differs by
at least two from every index above it. The cut-free part of a word
can therefore be partitioned stably into the lower and upper
subwords. If the cut generator occurs exactly once, cycle it to the
front and partition the rest. The result is Markov equivalent and
has the same Jones coefficient function. This gives a word form in
which the single crossing joins two separated generator intervals.
[Grouping proof](../Proofs/GeneratorCut.lean)

A further state-sum reduction would need to compare the two
smoothings at that crossing with the separate interval closures and
derive the coefficient convolution. The grouping theorem supplies
the ordered form for that comparison.
