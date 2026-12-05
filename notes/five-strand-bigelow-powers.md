# Positive powers of the Bigelow insertion

Lean proves that the standard five-strand unknot braid followed by any
positive power of Bigelow's commutator has a one-component closure and
nonunit Jones polynomial. The permutation certificate fixes each strand
of the commutator, so all powers preserve the base permutation.

The proof works at bracket parameter two. If (M) is the
five-dimensional block of the commutator and (A) that of the base
braid, the signed traces are (f_n=operatorname{tr}(A(-M)^n)).
A checked matrix equality gives an order-five recurrence for (f_n).
The matrix entries and recurrence coefficients are exact rationals.
Lean recomputes the block matrix and checks the matrix equality.

Put (B=2^{100}). The last recurrence coefficient is at least (5B),
and each earlier coefficient is at least (-B^2). The first five
values satisfy the growth inequalities (B f_i le f_{i+1}) for
(0 le i < 4), with (f_0=0) and (f_1>0). The induction uses
these bounds to propagate growth and proves (f_n>0) for every (n>0).

The reduced Burau matrix and writhe agree with those of the base braid.
At this parameter the five-strand Jones formula forces the
five-dimensional trace of a unit-Jones insertion to equal the base
trace, which is zero. The growth lemma excludes that possibility for
the entire positive-power family.

Lean 4.36.0 compiled the proof, and `leanchecker` replayed it.
The axiom audit allows only standard Lean axioms. The unrestricted
Jones detection question remains open.
