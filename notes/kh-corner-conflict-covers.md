# Signed covers of the corner loop conflict graph

[CornerConflictCovers.lean](../Proofs/CornerConflictCovers.lean) rewrites
the independent-set formula at a raw Jones endpoint as a sum over one
side of the bipartite conflict graph. Fix a selection on that side. The
available loops on the opposite side are precisely those with no
conflict with the selection. They have no conflicts among themselves,
so all their subsets are allowed. The sum of their parity signs vanishes
if any are available, since a chosen available loop pairs terms of
opposite sign. If no loops are available, only the empty subset
contributes. Each surviving selection therefore contributes its own
parity sign times the corner sign.

If the conflict graph is complete bipartite with two nonempty sides,
the covers are exactly the nonempty selections. Their alternating sum
is `-1`, yielding the negative of the corner sign. If one side is empty,
its empty selection covers the opposite side exactly when that side is
also empty, recovering the corner sign in that case.

## Zero raw endpoint for Jones polynomial 1

The isolated-loop obstruction ensures that the entire loop list on
either side covers the opposite side. If one side has exactly one loop,
the graph is complete bipartite and the corner sign must be negative.
If one side has exactly two loops, the empty selection is excluded and
the pair contributes `+1` before the corner sign. Each singleton cover
contributes `-1`. The coefficient is one only if neither singleton
covers and the corner sign is positive, or if both singletons cover
and the corner sign is negative. In particular, exactly one universal
loop on a two-loop side forces the raw endpoint to vanish under the
full-side cover condition.

## Checks

Built `Proofs.CornerConflictCovers` with the pinned Lean toolchain and
replayed it and `Proofs.CornerIsolatedLoop` with `lake env leanchecker`.
The axiom audit covers the signed cover formula, the empty-side and
complete bipartite evaluations, and the singleton and pair obstructions. Task lint and the
whitespace check passed. Nix was unavailable, so task commands used
`scripts/tasks` directly.
