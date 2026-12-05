# The cut order of a parallel selection

The corner smoothing has a directed successor permutation on its
closed grid vertices. For each selected crossing, cut the two outgoing
edges of the saddle sources. The sources for distinct selected
crossings are disjoint. Switching every selected crossing exchanges
the two old successors at each crossing, and the Lean proof identifies
this edge list with the successor graph of the switched smoothing.

On the cut tails, let `nextTail` follow the old smoothing to the next
tail and let `mate` exchange the tails at each selected crossing. The
component count of the completed graph is the quotient component count
plus the number of uncut circles. This contribution is fixed under the
switches. The old quotient uses `nextTail`, and the switched quotient
uses the map taking `a` to `nextTail (mate a)`.

The old quotient has two components for a nonempty parallel selection
in an adequate corner. The selected crossings all have the same
unordered pair of old circle representatives, and adequacy makes the
two representatives distinct. Each pairing through a crossing thus
exchanges tails from different original circles.

The cyclic-order relation is
`nextTail (mate (nextTail a)) = mate a` for every selected tail `a`.
Under this relation the switched quotient map is an involution.
It has no fixed points because a tail and its mate belong to different
old circles. Every two-element orbit contributes one component. If
`r` crossings were selected, there are `2 * r` cut tails and the quotient
count changes from two to `r`. Inserting this count in the second
coefficient proof gives detection under `ParallelCutOrdersReverse`.

What remains is to derive the cyclic-order relation in the concrete
grid. A geometric route is to represent the selected crossings by
disjoint arcs in the region between the two circles and prove the
boundary order relation for those arcs. The current Lean development
establishes the component count and detection conditional on that
relation.
