# Generator repetitions near the minimum length

A knot braid uses every generator. Omitting generator index zero-based
`i` preserves the two sets of strand positions on either side of that
gap. The resulting strand permutation has more than one cycle.

## When a generator occurs twice

Cycle the index word to start at its first occurrence of index `i`.
Write the result as `i B i D`, where both intervening words omit
`i`. Suppose each adjacent generator occurs at most once in the full
word. Each neighbor is absent from at least one of `B` and `D`.

If `B` contains neither neighbor, its permutation commutes with the
transposition at `i`. The two copies of that transposition cancel in
the strand permutation, which then preserves the original cut. If
`D` contains neither neighbor, the permutation instead preserves the
cut carried across the transposition at `i`. In the remaining cases
each arc omits the neighbor on the opposite side. One of the two
positions at gap `i` then returns to itself. Each case contradicts
the single-cycle criterion. The proof transports the invariant
subset from the cycled word to the original word using the inverse
of the prefix's strand permutation.

## One or two additional crossings

Remove one copy of each generator from the index multiset. If the
word length is the gap count plus one, exactly one index occurs
twice and every other index occurs once, contradicting the preceding
obstruction. With two extra crossings, both copies can belong to
one index, giving a triple occurrence. If the extra copies belong
to different indices, those two double occurrences must be adjacent.

[The Lean development](../Proofs/GeneratorRepetition.lean) checks
these statements for every strand count and every sign pattern.
The classification leaves at most two adjacent repeated generators
in the first nonminimal knot case. This identifies the repeated
part that needs to be retained in any reduction by destabilizations.
