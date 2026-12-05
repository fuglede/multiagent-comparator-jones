# Mixed doubled boundaries at nine crossings

The two cyclic arcs between copies of an outer generator must each
move the inner endpoint of that generator. The outer endpoint is
fixed by every other generator. If one arc also fixes the inner
endpoint, the closure permutation cannot be a single cycle.
[Permutation obstruction](../Proofs/GeneratorRepetition.lean)

An arc with exactly one crossing at the neighboring gap permits an
Artin move unless the outer crossings agree in sign and the middle
crossing has the opposite sign. A permitted move makes the outer
generator a singleton, allowing a one-crossing width reduction.
A mixed doubled boundary therefore requires two or more neighboring
crossings in each arc when this width reduction fails.
[Signed arc reduction](../Proofs/BoundaryDoubleReduction.lean)

On four strands write (i) for the doubled boundary, (j) for the
middle gap, and (k) for the opposite boundary. At nine crossings
with at most four (j)'s, there must be exactly two (j)'s in
each arc. Moving the inner endpoint requires at least one (k) in
each arc. The two arc lengths are therefore three and four. The
small kernel check of the unsigned arc permutations gives (jkj)
and one of (kjkj) and (jkjk). Cycling and commuting (i) with
(k) puts the spare (k) last.

If either consecutive (jkj) block permits a signed Artin move, it
lowers the middle multiplicity to three and preserves the mixed
boundary signs. This forces the previous width reduction. Otherwise
each block has equal outer signs and the opposite middle sign. The
profile thus depends on the first boundary sign, the common sign in
each (jkj) block, and the final (k) sign.
[Normal forms](../Proofs/FourStrandNineCrossingBoundary.lean)

At (A=2), the exact trace relation required by a unit Jones
polynomial fails for all sixteen profiles in each of the two
orientations. Lean checks the rational equalities using only the two
Burau blocks. If a unit-Jones knot in the original class reduces in
width, the unit polynomial is preserved and the resulting three-strand
word is an unknot by the existing theorem.
[Detection theorem](../Proofs/FourStrandNineCrossingMixedDetection.lean)
