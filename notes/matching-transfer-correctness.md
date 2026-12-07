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

## Checked row laws and coefficient agreement

`Proofs/ExactJonesMatchingRows.lean` proves the vertical laws for the first
and later rows. `Proofs/ExactJonesMatchingCapRows.lean` proves the cap-cup
laws. When the capped endpoints are partners, their component projects to
one empty slot. Otherwise their partners form a new open pair. The new cup
and all through edges are present in both cases.

`Jones.ExactEvaluator.fastPolynomial_correct` instantiates the checked model
on valid arrays and proves coefficient agreement for every braid and integer
exponent. The empty word uses the identity closure count. The one-strand case
is included by the same model.

The changed modules compiled with the pinned Lean toolchain and passed
`leanchecker`. A targeted `lake check --from-export` of the coefficient
theorem accepted the proof using `propext`, `Classical.choice`, and
`Quot.sound` only. The evaluator's existing self-check matched 13 fixtures
and 360 words on one through four strands of length at most three.
