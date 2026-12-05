# Integral powers of the Bigelow insertion

The standard five-strand unknot braid followed by any integral power of
Bigelow's commutator has a one-component closure. Lean proves that its
Jones coefficient function is one precisely at exponent zero.
The commutator and its inverse fix each strand of the base permutation.

The proof works at bracket parameter two. Let (U) denote the
five-dimensional block of the base braid. For either direction of the
power, let (M) denote the block of the commutator in that direction.
The signed traces are (f_n=operatorname{tr}(U(-M)^n)). The same
order-five recurrence holds in both directions. Lean recomputes both
block matrices and checks the recurrence matrix identities over
the rationals.

Put (B=2^{100}). The last recurrence coefficient is at least (5B),
and each earlier coefficient is at least (-B^2). The first five
values satisfy (B f_i le f_{i+1}) for (0 le i < 4), with
(f_0=0) and (f_1>0). The induction propagates these growth
inequalities and proves (f_n>0) for every (n>0).

All insertions preserve the reduced Burau matrix and writhe of the
base braid. At bracket parameter two the five-strand Jones formula
forces the five-dimensional trace of a unit-Jones insertion to equal
the base trace, which is zero. The growth lemma excludes every
nonzero exponent.

Lean 4.36.0 compiled the proof, and `leanchecker` replayed it.
The axiom audit allows only standard Lean axioms. The unrestricted
Jones detection question remains open.
