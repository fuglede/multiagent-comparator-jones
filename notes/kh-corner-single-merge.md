# The second raw corner coefficient

[CornerLoopIndependence.lean](../Proofs/CornerLoopIndependence.lean)
generalizes the split criterion from constant codes to arbitrary
smoothing codes. A selection of distinct switches increases the circle
count by its full length exactly when each switch is individually a
split and each pair is compatible. This uses the same intersection of
connectivity relations after the singleton splits. The constant-code
results retain their original statements.

[CornerSingleMerge.lean](../Proofs/CornerSingleMerge.lean) relates the
deficit in circle count to the number of merges in any ordering. Each
split increases the count by one and each merge decreases it by one.
A selection whose deficit is two fails independence, so it contains
either a nonloop crossing or a pair of incompatible loops. Switching
that witness first accounts for the entire deficit. The remaining
switches are pairwise compatible splits in the witness smoothing.
Conversely, any witness and compatible remainder give deficit two.

Let `f` be the number of free circles in the constant smoothing and
let `S` be a selection of switches. An all-split selection has
`f + |S|` free circles and contributes that multiplicity at the second
raw degree. A single-merge selection contributes its unique extremal
labeling there. Selections with more merges have their entire labeling
support farther inward. The state sign is the corner sign times
`(-1)^|S|` in all three cases.

Subtracting `f` times the raw endpoint coefficient from the next
coefficient leaves the corner sign times the sum of two quantities.
The first is the independent-set size moment with parity signs. The
second is the signed count of the single-merge selections. For Jones
polynomial 1, the signed correction is `-f` when the raw endpoint
degree is zero, `1` when the second raw degree is zero, and `0` when
both degrees are nonzero. The two degrees are distinct.

## Checks

Built `Proofs.CornerSingleMerge` and `Proofs.CornerIsolatedLoop` with the
pinned Lean toolchain. Replayed both modules and the two modified
dependencies with `lake env leanchecker`. The axiom audit covers the
generalized independence theorem, the deficit characterization, and
the second coefficient identities. Task lint and the whitespace check
passed. Nix was unavailable, so task commands used `scripts/tasks`
directly.
