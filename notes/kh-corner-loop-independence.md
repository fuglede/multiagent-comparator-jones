# Extremal corner states and loop compatibility

Choose a braid and either constant smoothing. A corner loop is a crossing
whose singleton toggle splits a circle. Two distinct loops are compatible
when toggling both increases the corner circle count by two. The same-side
saddle count implies that any incompatible pair has opposite side tags.

## Checked characterization

[CornerLoopIndependence.lean](../Proofs/CornerLoopIndependence.lean) proves
that a selection of `k` toggles increases the circle count by `k` exactly
when the selected crossings are pairwise compatible corner loops. The
argument uses the resolution graph on the cut vertices. When a toggle is a
split, the extra edge joining the two graphs in the saddle decomposition
connects two distinct components. A path in the joined graph either stays
in one component or passes between those two components using the edge.

For a maximal selection, any ordering consists entirely of splits and any
subselection remains maximal. The final connectivity relation is the
intersection of the corner connectivity relation with the connectivity
relations after the individual singleton splits. To add a compatible
loop, apply this intersection description to its two saddle tails. All
earlier singleton splits keep those tails connected by pairwise
compatibility, so the new toggle is still a split.

The fastest possible increase in circle count matches the change in the
crossing contribution to the quantum degree. Such a state contributes its
unique extremal reduced labeling. Every other state contributes zero to
the raw endpoint. Thus the raw endpoint coefficient is the corner sign
times the sum of `(-1)^|S|` over independent sets `S` of the bipartite loop
conflict graph. Each independent set includes only corner loops.

[CornerIsolatedLoop.lean](../Proofs/CornerIsolatedLoop.lean) pairs those
sets by toggling an isolated loop. The coefficient therefore vanishes
even when both sides contain loops. When the endpoint degree is zero and
the Jones polynomial is a unit, the coefficient is one. Every loop then
has an incompatible neighbor on the opposite side.

## Checks

Built `Proofs.CornerIsolatedLoop` with the pinned Lean toolchain and
replayed it, `Proofs.CornerLoopIndependence`, and the four modified
dependencies with `lake env leanchecker`. The axiom audit covers the
connectivity intersection, the independence criterion, the conflict
bipartition, the coefficient formula, and the isolated-loop obstruction.
Task lint and the whitespace check passed. Nix was unavailable, so task
commands used `scripts/tasks` directly.
