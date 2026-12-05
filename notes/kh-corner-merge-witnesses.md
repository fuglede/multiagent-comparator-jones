# Small merge witnesses and the Jones coefficients near a raw endpoint

[CornerSingleMerge.lean](../Proofs/CornerSingleMerge.lean) extracts a
one- or two-crossing witness from any selection that fails the
independence test, starting from an arbitrary smoothing. Switching the
witness gives a deficit of exactly two circles. A singleton witnesses a
merge directly. A pair first splits a circle and then merges two.

[CornerMergeWitnesses.lean](../Proofs/CornerMergeWitnesses.lean) iterates
the extraction. For a state with at least `k` merges, switching the
initial witness leaves a residual selection with at least `k - 1`
merges relative to the changed smoothing. The union of the extracted
witnesses has at most `2 * k` switches and deficit exactly `2 * k`.
Reordering this union as a subselection of the original switch list
preserves its smoothing and deficit. The reverse implication uses the
bound of one extra circle per additional switch.

At distance `2 * r` inward from a raw endpoint, a state with more than
`r` merges has no label support. The tests for `k` and `k + 1` witnesses
identify any exact merge count `k ≤ r`, so no tested subset exceeds
`2 * (r + 1)` switches. The merge count and the selection length recover
the number of free circles from the constant smoothing's count. The
label multiplicity then follows from the quantum degree shift. The code
enumerates bounded sublists for the witness tests and still sums over
all switch selections for the coefficient.

The raw endpoints bound the coefficient support and all supported
degrees have the same parity. The finite criterion checks that zero is
within the raw interval, the parity is even, and each aligned
coefficient agrees with the polynomial 1.

## Checks

Built `Proofs.CornerMergeWitnesses` with the pinned Lean toolchain and
replayed it and `Proofs.CornerSingleMerge` with `lake env leanchecker`.
Audited the witness theorems, executable characterization, and finite
criterion. Small Lean evaluations checked a one-crossing stabilization
and a positive trefoil. Task lint and the whitespace check passed. Nix
was unavailable, so task commands used `scripts/tasks` directly.
