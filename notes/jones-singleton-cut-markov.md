# Markov reduction at a singleton cut

The grouped cut has a singleton crossing between disjoint lower
and upper braid words. The overlapping product shifts the upper
word one position to the left, sharing one strand with the lower
word. The Lean proof relates these two presentations by the
defining Markov moves, for either sign of the cut crossing.

A descending chain shifts every generator strictly above its
bottom index down by one when it passes to the left of the
chain. The proof uses distant commutations and the signed local
braid relation. In the cut word, take the chain from the last
generator down to the cut. Its tail without the cut commutes
with the lower word. Insert that tail and its inverse, then use
the shift relation to reindex the upper word. Applying the same
shift to the inserted chain rewrites the remaining seam crossing
as a conjugate of the last generator. Cycling and right
destabilization give the overlapping product.
[Signed chains](../Proofs/SignedBraidStairs.lean) ·
[Overlap conversion](../Proofs/SingletonCutMarkov.lean)

Artin moves lift within either factor. The upper right
stabilization lifts directly. The lower right stabilization
adds a strand at the shared boundary and is covered by the
conversion just proved. A cycle whose moved block stays away
from the shared strand also lifts.
[Lifted moves](../Proofs/OverlapMarkovMoves.lean)

For a two-strand factor, the verified Artin cancellation normal
form reduces any unit-Jones word to a single signed crossing.
The corresponding stabilization removes that crossing in the
overlapping product. A one-strand factor is empty. Combining
these reductions with the unit-factor theorem excludes singleton
generators among the first or last two gaps of a minimum-width
counterexample.
[Two-strand normal form](../Proofs/TwoStrandDetection.lean) ·
[Small-factor reduction](../Proofs/SingletonCutSmallFactor.lean)

For arbitrary factors the remaining formal step is to remove
an unknot summand whose reduction uses cycling at the shared
strand. Birman and Menasco prove the geometric analogue in
Lemma 3 of their Markov theorem paper.
[On Markov’s Theorem](https://arxiv.org/pdf/math/0202186)
