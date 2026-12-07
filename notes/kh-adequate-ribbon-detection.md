# Unit Jones detection at an adequate corner

The first-return graph of the ribbon boundary has two darts at each
original closure vertex. Tag each dart by whether its direction
agrees with the alternating smoothing orientation. The checked
tile table identifies returns in the agreeing tag with the smoothing
successor, and returns in the opposite tag with the predecessor of
the other smoothing. Both return maps retain their tag. Each selected
crossing switches the smoothing in exactly one tag. Direction reversal
and vertex encoding preserve the component counts, so the boundary
count is the sum of the two circle counts.

Write `v` for the circle count at an adequate corner. Select `r`
crossings from one parallel class. All selected bands connect the
same two distinct original graph components. The Euler certificate
therefore gives `2*v + r - 2` boundary circuits after the bands are
added. The unmodified ribbon boundary has two copies of the original
smoothing, giving the initial count `2*v`.

For any nonempty selection of `s` crossings at an adequate corner,
the first switch merges two circles and each further switch adds
at most one. That gives the bound `v + s - 2`. If both tags had
nonempty selections, the two bounds would give a sum at most
`2*v + r - 4`, contradicting the exact ribbon count. Thus one
tag carries every selected switch, and the other contributes the
original `v` circles. Subtracting that contribution proves the
parallel circle count `v + r - 2`.

Applying the signed second-coefficient sum gives the factor
`v - 1 - e`, where `e` is the number of reduced corner edges.
Unit Jones makes the coefficient vanish. The corner graph then
has the tree edge count, so the existing corner graph theorem
gives a sign-uniform braid and detects the unknot. This closes
the adequate-corner argument in Lean. Detection for a general
unit-Jones braid remains open.
