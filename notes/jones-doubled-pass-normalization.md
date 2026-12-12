# Two-pass form for interleaved doubled braids

The [arbitrary-width reduction](jones-sparse-generators.md) now
gives a paper proof of detection for doubled braids, including
the case of a single exceptional generator described there.
The [integer recurrence](../Proofs/TwoPassContinuant.lean) checks
the coefficient condition for increasing passes in Lean.

Keep the signed subword on each single generator and each adjacent
pair. These projections determine the word up to distant
commutations. To prove this, take the first crossing of one word.
In the other word, its single-generator projection specifies the
first occurrence at that index and its sign. The adjacent-pair
projections imply that every crossing before that occurrence is
distant. Move the crossing to the front and recurse on the suffix.
[Projection completeness](../Proofs/AdjacentProjection.lean)

When each generator occurs twice and adjacent pairs interleave,
grouping first occurrences and then last occurrences preserves
these signed projections. Each pass contains every generator once.
The unsigned projections agree between the passes, so the second
pass can adopt the generator order of the first while retaining its
own signs. This result holds at arbitrary width.
[Two-pass form](../Proofs/DoubledPasses.lean)

At six gaps there are 32 representative orders. Obtain them by
starting with index zero and inserting indices one through five
at the front or back. A kernel check covers the adjacent
projections of all 720 possible unsigned orders. A second check
verifies the sequence of cyclic moves to increasing order for
each representative. Moving a generator from the front of both
passes to their ends swaps its two signs. In particular, the
homogeneous signs within the two boundary pairs survive the
cyclic moves.
[Unsigned cover](../Proofs/SixGapPassOrders.lean) ·
[Cyclic normalization](../Proofs/SixGapCyclicOrders.lean)

The doubled seven-strand family either narrows while preserving
excess or reduces to one of 64 signed words with two increasing
passes. The signs of the two outer generators and the four
crossings at the middle two generators determine the list.

An exploratory Lean run of `ExactEvaluator.fastPolynomial`
flagged eight words as unit. In four, both outer generators are
positive and exactly one of the four middle crossings is negative.
The other four have all signs reversed. The bounded shortening
check with fuel two and zero length-preserving edits returned
false on all eight. A trial of the reference polynomial reached
its time limit. The evaluator flags and the shortening trial
are diagnostics. The listed family still needs a detection proof.
[Signed cover](../Proofs/SixGapCyclicOrders.lean)
