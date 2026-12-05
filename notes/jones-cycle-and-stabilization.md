# Cyclic and stabilization invariance

The exact Jones coefficient function is invariant under cyclic
permutation and under both signs of stabilization at either end of
the word. These results use the defining smoothing graphs and
(A)-exponent normalization in `Statement.lean`.

## Moving the cut

The [graph projection lemma](../Proofs/GraphComponentProjection.lean)
preserves component count when a surjective vertex map has connected
fibers, maps each source edge to a path, and lifts each target edge
to a path. Apply it to the closure arcs to identify the top row with
the bottom row. The [resulting graph](../Proofs/CircularSmoothingGraph.lean)
has a cyclic row index. Advancing the cut permutes these indices and
keeps each row smoothing. This proves equality of state loop counts.

[The coefficient proof](../Proofs/JonesCyclicInvariance.lean) regroups
the finite sum over states of the concatenated word. The crossing
weights and writhe agree after cycling.

## Adding an outer strand

For right stabilization, the vertical smoothing closes the added
strand in a separate circle. The cap and cup subdivide the original
rightmost closure arc. [Lean checks both counts](../Proofs/StabilizationSmoothing.lean)
with the graph projection lemma. If the sign exponent is (s), the
sum of the two states is (-A^{3s}) times the state before stabilization.
The extra writhe cancels this factor in the
[normalized coefficient calculation](../Proofs/JonesStabilization.lean).

[Reversing the column order](../Proofs/JonesHorizontalReflection.lean)
keeps the signs and every smoothing count. It converts a left
stabilization to a right stabilization of the reflected word and
proves exact coefficient preservation at the left end.

These statements allow exact Jones hypotheses to be carried through
outer-strand trimming. They cover unbounded word length and braid width.
