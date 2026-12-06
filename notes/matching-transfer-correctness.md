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

## Checked array invariant and closure

`Proofs/ExactJonesMatching.lean` proves that identity and admissible cap-cup
updates preserve a fixed-point-free involution on the boundary indices. Its
pointwise update lemma identifies the four changed entries when the cap
joins distinct pairs. A cap on an existing pair leaves the array unchanged
and reports one closed loop.

`Proofs/ExactJonesMatchingDiagram.lean` proves that interpreting the array's
pairs as components gives a partition of the two boundary rows. Two vertices
are in the same component exactly when their labels agree.
`Proofs/ExactJonesMatchingClosure.lean` carries that invariant through the
label replacements, proves that the final label count is the graph closure
count, and evaluates the identity closure to the strand count.

The remaining work is to prove that advancing one row in the graph produces
the boundary diagram of the updated array, with an empty slot for any new
circle. This supplies the row laws of the model used by the conditional
coefficient theorem.

The changed modules compiled with the pinned Lean toolchain and passed
`leanchecker`. The new theorems use only the permitted axioms `propext`,
`Classical.choice`, and `Quot.sound`.
