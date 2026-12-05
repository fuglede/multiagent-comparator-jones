# Four-strand detection through seven crossings

The theorem takes a four-strand braid word, a length bound of seven,
the knot condition, and unit Jones coefficients. An outer singleton
destabilizes to a three-strand word with the same coefficient function.
A middle singleton is handled by the two interval factors and their
two-strand reductions.

A knot word uses each generator, and an odd number of crossings is
necessary for a four-cycle. If every generator occurs at least twice,
these facts force length seven. A finite check covers every unsigned
seven-letter word with a four-cycle and no singleton by one of the
24 cyclic representatives listed in the proof. Markov cycling
transports both hypotheses.

For each representative the sign check keeps the first crossing
positive. Global sign reversal preserves the closure permutation,
inverts the exponents in the Jones polynomial, and maps each defining
Markov move to a Markov equivalence. There are 64 retained signings
per representative.

The verifier first tries a shortening move. It then tests the exact
four-strand trace equation at the rational bracket parameter $A=2$.
A failed trace equation excludes unit coefficients. When that
equation holds, the verifier checks a Markov reduction to one of the
known detection classes. The search uses at most eight moves, with
at most four length-preserving Artin rewrites, and permits a cyclic
cut before each move. The kernel checks the cover and every
representative, so the results cover all words in the stated bound.

`lake build Proofs.FourStrandSevenCrossings` verifies the
dependency chain. Kernel replay targets `SignedArtinMoves`,
`BraidMirror`, `BraidReductionCertificate`, and
`FourStrandSevenCrossings` under `Proofs`.
