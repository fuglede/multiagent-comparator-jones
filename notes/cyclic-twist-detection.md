# Jones detection from clear cyclic repeats

For a braid homogeneous by generator, each gap uses only one
crossing sign. For an occurrence of a repeated generator, suppose
there is an arc in the cyclic word to another copy of that crossing
on which every intervening crossing has the opposite sign or uses
a disjoint pair of columns. Call such an arc clear. The choice of
arc can differ at each occurrence.

At either constant resolution, a cap row with a clear repeat can
be switched to a vertical row. The repeated cap pairs the two
columns at one end of the arc. Each intervening row carries both
columns straight through, so the pair is still connected at the
switched row. Reinstating its cap splits one circle. Cyclic
invariance of the closure count permits the arc to pass through
the closure. A vertical row of the original constant resolution
also loses a circle when switched, since homogeneity ensures its
gap carried no cap. If all generators repeat, these arguments give
two-sided adequacy and exclude unit Jones coefficients for every
nonempty word in the class.

At a singleton cut the two factor words are generator-interval
projections of the cyclic word with the singleton removed. An arc
between two retained copies still exists after this deletion and
filtering. Translating an interval preserves equality, sign, and
column disjointness. A generator repeated in a factor also repeated
in the original word, so the condition descends to both factors.
The two factor words of a one-component unit-Jones closure are
one-component unit-Jones words. By induction on braid width, the
factor words have minimum length. Reinstating the singleton gives
minimum word length for the original knot word, which detects the
unknot by the existing Markov reduction.

The earlier neighborhood criterion supplies a clear arc by choosing
an immediate equal crossing or, for an isolated gap, the first copy
encountered. A Lean example on four strands uses the word
$\sigma_2\sigma_3^{-1}\sigma_2^2\sigma_1^3\sigma_3^{-2}$.
Its first crossing reaches its next repeat across an opposite-sign
neighboring generator. The word has knot closure and satisfies the
cyclic criterion. It fails the earlier criterion at its first
crossing because the first crossing has no identical immediate
neighbor and a same-sign crossing shares one of its columns.
The example excludes unit Jones without evaluating a Jones state sum.
