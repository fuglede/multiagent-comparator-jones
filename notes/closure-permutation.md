# Closure components and strand permutation cycles

The permutation follows each starting column down the braid, applying the
transposition at every row. The crossing sign plays no role.
`Jones.ClosurePermutation.strandPermutation_bijective` proves that following
the reversed word gives its inverse.

[ComponentGraph.lean](../Proofs/ComponentGraph.lean) certifies the partition
fold from `Statement.lean` for any duplicate-free vertex list containing all
edge endpoints. Flattening the partition preserves the vertex list up to
permutation. Components remain nonempty, and two vertices share a component
exactly when the undirected graph connects them. The generic lemmas take
explicit vertex and edge lists so they also apply to smoothed-row graphs once
their endpoints are shown to lie in the grid.

[ClosurePermutation.lean](../Proofs/ClosurePermutation.lean) projects a vertex
to the bottom column reached by following its remaining crossed rows. A row
edge projects to a single column. A closure arc projects to an edge from a
column to its image under the strand permutation. Every vertex reaches the
bottom, and every edge of the permutation graph lifts to a closure arc
followed by a strand path.

The least bottom columns in the closure components are therefore exactly
the least columns in the permutation cycles. The two lists have the same
membership and each is duplicate-free, so their lengths agree.
`cycleRepresentatives` computes these minima by joining the permutation
edges on one row of vertices. The public theorems identify
`componentCount` with `cycleCount` and `IsKnot` with a single cycle.
The empty word has one cycle per strand, and the one-strand case always
has one component.
