# Jones detection with at most two excess crossings

The [Lean theorem](../Proofs/NearMinimumJonesDetection.lean) applies to
any braid word of length at most (n+2) on (n+1) strands. If the
closure has one component and all normalized Jones coefficients
agree with the unit polynomial, the closure is Markov equivalent
to the unknot.

A knot word uses every adjacent generator. At length (n), each
generator occurs once. At length (n+1), one generator would occur
twice without a repeated neighbor, which the
[permutation argument](generator-repetition-obstruction.md) excludes.
At length (n+2), the repeated generators consist of one triple
occurrence or two adjacent double occurrences.

[LeftDestabilization](../Proofs/LeftDestabilization.lean) trims the
singleton generators outside the interval containing the repeats.
Each trim is a cyclic permutation followed by an outer-strand
destabilization. Both operations preserve the
[exact Jones coefficient function](jones-cycle-and-stabilization.md).
The resulting word uses at most two gaps, so the
[three-strand theorem](three-strand-automatic-detection.md) proves
that the smaller closure is the unknot. Composing with the trimming
sequence gives the Markov certificate at the original width.

The reusable interval criterion applies whenever every generator
outside some interval of at most two gaps occurs once. It places no
bound on how often the generators within the interval occur.
