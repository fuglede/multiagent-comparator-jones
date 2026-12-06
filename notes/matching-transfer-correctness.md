# Boundary-matching transfer correctness

## Checked Laurent weights

`Proofs/ExactJonesTransferAlgebra.lean` proves that `addState` preserves the
weighted sum of the hash map after adding the new contribution. The proof
covers deletion when the accumulated sparse polynomial becomes empty.
Using this law for the two updates at each crossing gives a backward
recurrence for evaluating `fastPolynomial` at every nonzero rational.
The recurrence starts from the same raw identity matching and ends with the
same raw closure count as the executable evaluator.

`Proofs/ExactJonesTransferSoundness.lean` proves coefficient-wise agreement
with `jonesCoefficient` given a boundary matching model that agrees with
these raw operations. The proof uses the checked model's component count
for each smoothing state and Laurent evaluation separation. The model may
have an arbitrary state type, with identity, closure and cap agreement as
explicit hypotheses.

The remaining work is to instantiate this model on the evaluator's arrays
at arbitrary width. This requires proving the matching invariant, the
geometric cap-cup and vertical row laws, and the correctness of the closure
label merges. The conditional coefficient theorem does not prove these
premises.

The four changed modules compiled with the pinned Lean toolchain and passed
`leanchecker`. The new theorems use only `propext`, `Classical.choice`, and
`Quot.sound`.
