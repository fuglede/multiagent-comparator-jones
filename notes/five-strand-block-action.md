# The five-dimensional Temperley–Lieb action

The checked five-strand trace formula uses the traces of the
one-dimensional, reduced Burau, and five-dimensional blocks.
`Jones.TL₅.fastFiveBlockTrace_eq` gives a direct evaluator for the last
trace. It advances five rows, each with five entries, once per crossing.

The 840 cap composition checks compare monomial maps for every diagram,
cap index, and source column in the five-dimensional block. They prove
that a cap update to a row agrees with the checked matching transfer.
Linearity gives the word action and `block1WordMatrix_append`, the matrix
multiplication formula for consecutive words. The row-action and multiplication identities hold over any commutative
coefficient ring.

The evaluator makes it possible to compute exact small-matrix recurrences
for candidate families. The normalized Jones formula itself still supplies
the link between the two block traces and the invariant.

The module was compiled with Lean 4.36.0 against the exact revised
five-strand source and independently replayed with `leanchecker`.
The axiom audit allows only standard Lean axioms. The trivial braid and
four successive positive stabilizations give traces 5 and 0,
respectively, at bracket parameter two.

## Traces at bracket parameter one

`standardBurauTrace4_atOne` identifies the reduced Burau trace at one
with the number of fixed strands of the closure permutation minus one.
The adjacent coordinate differences intertwine the Burau generators
with the strand transpositions. Taking the trace telescopes the
coordinate contributions, leaving the fixed strands and the removed
trivial direction.

A five-strand knot has no fixed strand. Its reduced Burau trace is
therefore (-1). Its writhe is even, and its Jones value at one is
(1). Substituting these identities into the five-strand trace formula
gives `fiveBlockTrace_atOne_of_knot`, which says that the
five-dimensional trace is zero.

The new declarations compiled with Lean 4.36.0, passed independent
kernel replay, and use only standard Lean axioms.
