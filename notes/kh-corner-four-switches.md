# The two-merge threshold for selections of corner loops

[CornerFourSwitches.lean](../Proofs/CornerFourSwitches.lean) checks the
interaction between two compatible splitting switches and two other
loop switches. A merge joins exactly its two incident circles. Thus two
saddles each merge, when processed in succession, precisely when both
initially meet separate circles and their unordered incident pairs are
different.

After the first two compatible splits, the connectivity relation is the
intersection of the original relation and the two singleton split
relations. If each remaining loop's tails are separated, each loop has
a nonempty set of conflicts with the two splits. Equality of those sets
is equivalent to equality of its incident pair. For the reverse
implication, start with a split that separates both pairs. This aligns
their tails on the two sides of the split. The second split can separate
corresponding tails in at most one of those two circles. Its singleton
connectivity determines the remaining correspondence by whether both
pairs cross that split or both stay connected. The result is a nonzero
determinant over `F₂` exactly when the two remaining switches both merge.

[CornerLoopMergePattern.lean](../Proofs/CornerLoopMergePattern.lean)
uses the small witness theorem to classify the two-merge threshold. A
two-merge witness uses at most four switches. Switching all its loops on
one side first gives only splits. At least two loops are therefore
needed on each side, so the witness consists of two loops per side.
This identifies it with a nonzero two-by-two minor of the conflict
graph. Conversely, such a minor gives a four-switch witness, whose
circle deficit persists in the full selection.

In a bipartite graph, absence of these minors means that any pair of
conflict edges across the sides also has both cross edges. To see the
equivalent statement about vertices, choose an incident edge at each
of two opposite-side nonisolated vertices. A missing edge between the
chosen vertices would give a nonzero minor. A one-merge selection has
at least one conflict and no such minor. Its contribution to the second
coefficient is therefore read directly from the conflict graph and the
size of the selection. Selections containing a nonloop crossing still
use the general single-merge test.

## Checks

Built `Proofs.CornerLoopMergePattern` and `Proofs.CornerIsolatedLoop`
with the pinned Lean toolchain. Replayed five modules with
`lake env leanchecker` and inspected the axioms of the connectivity,
minor, merge, and coefficient theorems. Task lint and the whitespace
check passed. Nix was unavailable, so task commands used `scripts/tasks`
directly.
