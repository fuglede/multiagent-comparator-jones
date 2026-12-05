# The eleven-crossing problem on four strands

At five gaps or more, every eleven-crossing word lies within the
six-excess theorem. At four gaps, knot closure forces even word length,
so the ten-crossing theorem applies. At two gaps or fewer, the
three-strand theorem applies independently of word length. Thus only
exactly eleven crossings on four strands require a new argument.

A singleton generator collapses the length to ten. Otherwise each
generator occurs at least twice. Cycle to a middle crossing and commute
the outer generators within each block between middle crossings. Then
choose a middle-start, block-ordered cyclic rotation of least base-three
index code. Lean proves that such a rotation can be reached by induction
on the code. Each step to a lower code preserves the knot and the Jones
coefficients.

The unsigned list is generated recursively from the allowed transitions
between indices. The filters require two occurrences per generator,
one closure cycle, and the least code condition. A signing with a mixed
run of equal indices shortens by cancellation. The remaining signings
must pass the integer trace test at bracket parameter two. The reduction
retains the exact Jones hypothesis for each candidate.

The target for Markov replay accepts a word of length at most ten, or
a word of length at most eleven with a singleton generator. Lean proves
that every accepted replay settles the original candidate under the
knot and unit Jones hypotheses.

An exploratory Lean execution counted 927 unsigned orders. This count
is a diagnostic and is not needed for the coverage theorem. The signed
candidates still need to be resolved.
[Lean development](../Proofs/ElevenCrossingWidthReduction.lean)
