# Eleven crossings with two middle crossings

Cycle the word to a middle crossing. Between the two middle crossings,
the outer generators commute, so each block can be ordered with the first
generator before the third. A singleton can already be collapsed to
reach ten crossings. With all generators repeated, closure permutation
and the block order leave 64 unsigned orders.

A run with mixed signs contains an inverse pair and can be shortened.
It therefore suffices to assign a constant sign to each run and retain
the signings that pass the integer Jones trace at bracket parameter two.
The evaluation leaves 160 signings. The proof retains the exact Jones
hypothesis throughout the Markov reductions.

A bounded search of adjacent Artin moves and cyclic rotations found
28 distinct recipes for these signings. The Lean proof checks the
recipes directly. Each certificate reaches a word of length at most ten,
or a word of length at most eleven with an exposable singleton.
Singleton collapse in the latter case gives the ten-crossing bound.
[Lean proof](../Proofs/FourStrandElevenTwoMiddle.lean)
