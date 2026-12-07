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
