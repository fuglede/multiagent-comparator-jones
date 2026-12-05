# Destabilization at either end of a braid word

The challenge defines stabilization at the rightmost strand.
[LeftDestabilization](../Proofs/LeftDestabilization.lean) derives
the corresponding move at the leftmost strand from the same
Markov relation, for positive and negative crossings.

Write `D_m` for the positive word of generator indices
`m-1, …, 0` inside the given braid group. Two identities use the
signed Artin relations.

- A signed generator of index `i+1` on the right of `D_m` can
  slide to its left as index `i` whenever `i+1 < m`.
- In a braid group with at least `m+1` gaps, conjugating the
  signed generator of index zero by `D_(m+1)` gives the
  signed generator of index `m` conjugated by the inverse of `D_m`.

For the left stabilization of a word on `n+1` strands, conjugate
by `D_(n+1)`. The first identity slides the shifted copy of
the original word back to its unshifted indices. The second
identity moves the stabilization crossing to the rightmost gap.
Cycling leaves that crossing to the right of a conjugate of
the original word. Apply right destabilization and undo the
remaining conjugation.

## Reducing to an interval

A crossing at an outer generator that occurs once can be cycled to
the end and destabilized. Lean checks that the narrower word has
the same multiplicities at the remaining generator positions.
Inductively, if every generator outside an interval occurs once,
the closure has a Markov-equivalent braid with one gap per index
in that interval.

In a local Lean preview with the generator-repetition proposal,
this reduces every knot word with two crossings above the gap
count to a braid on at most three strands. The interval has one
index for a triple occurrence and two for adjacent double
occurrences. Transferring the Jones coefficient through the
destabilizations is the remaining input for detection in this
length class.
