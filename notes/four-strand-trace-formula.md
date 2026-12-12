# The four-strand Jones trace formula

[FourStrandJonesTrace.lean](../Proofs/FourStrandJonesTrace.lean) connects
the exact Jones state sum to two reduced Burau traces for every
four-strand word and every nonzero rational bracket parameter.

Let `w` be the writhe, let `δ = −A² − A⁻²`, and put `t = A⁻⁴`.
Write `T₃` for the trace of the three-dimensional reduced Burau product
and `T₂` for the reduced Burau trace of the three-strand word obtained
by sending the third generator to the first. Then

```text
δ V(A) = (−1)^w A^(−2w) [(δ⁴ − 3δ² + 1) + (δ² − 1) T₃(t) + T₂(t)].
```

The formula uses the normalized Jones evaluation of
`ExactEvaluator.referencePolynomial` at `A`. When the challenge's
coefficient function equals `oneCoefficient`, Lean gives the explicit
constraint

```text
T₃(t) = [δ (−1)^w A^(2w) − (δ⁴ − 3δ² + 1) − T₂(t)] / (δ² − 1).
```

The denominator is positive over the rational parameters in the
theorem. The identity `δ² − 1 = (A² − A⁻²)² + 3` proves positivity.

The [cyclotomic construction](four-strand-cyclotomic-jets.md) uses
the trace formula to produce hyperbolic braid-index-four knots
matching any prescribed finite root-of-unity jets of the unknot.

## Derivation

The boundary of a four-strand smoothing has four through strands, one
cap and cup, or two caps and two cups. This gives fourteen diagrams.
[FourStrandSmoothing.lean](../Proofs/FourStrandSmoothing.lean) verifies
each local transition and closure using the defining row edges. The
new [boundary transfer lemma](../Proofs/BoundaryMatchingTransfer.lean)
extends these checks from rows zero and one to words of arbitrary
length. The three-strand proof uses the same lemma.

The one-cup block has dimension three. A cap at the existing cup
contributes a loop, one at an adjacent gap moves the cup, and one at
a disjoint gap kills the state in this block. The fully paired block
has dimension two. Each basis state is the parallel or nested pairing.
Its first and third cap operators agree. The matrices in
[FourStrandTrace.lean](../Proofs/FourStrandTrace.lean) include the
diagonal changes of basis to the usual Burau matrices at `t = A⁻⁴`.

The trace weights are `δ⁴ − 3δ² + 1`, `δ² − 1`, and `1`. The
weighted trace gives `δ^k` on a boundary diagram whose closure has
`k` circles, and appending a cup multiplies by `δ` for each circle
closed behind the boundary. Removing the vertical factor `A^s`
at a crossing of sign exponent `s` leaves the cap weight `A^(−2s)`.
The resulting sum and the weighted trace obey the same recursion.
The extra factor `δ` restores the circle removed in the normalized
state sum.

The identity is an all-word constraint for the four-strand case.
A detection proof still needs to turn those trace constraints into
Markov reductions, or to exhibit a unit-Jones word with a certified
nontrivial closure.
