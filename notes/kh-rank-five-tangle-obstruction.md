# Rank-five Alexander and tangle constraints

The reduced instanton rank of a rank-five candidate is five, and its
Alexander polynomial is one, under the inputs recorded in the
[small-rank obstruction](kh-small-rank-obstruction.md).
The Alexander Euler coefficient vanishes at the positive genus, so the
nonzero top summand has even dimension. Symmetry gives the same dimension
at the negative genus. The center has odd dimension, so the available five
generators force dimensions two, one, and two in degrees (-g,0,g).
Baldwin–Sivek’s genus-one classification at top rank two gives an Alexander
coefficient of (2) or (-2) at degree one. Consequently (ggeq2).
[Baldwin–Sivek, Propositions 2.4 and 4.3](https://arxiv.org/abs/2211.03743)

The first Alexander maps have shifts (1) and (-1), and the occupied
degrees have no adjacent pair. Both maps vanish, so their mapping cone
has rank ten. The unreduced instanton spectral sequence and the reduced
to unreduced Khovanov rank formula now force unreduced rational Khovanov
rank ten and zero rank loss in the sequence. Equality in the basepoint
rank formula forces its connecting map to vanish. Equality in the
Bar–Natan mapping-cone formulas excludes torsion summands of exponent one.
The tangle-module comparison then excludes a proper rational replacement
to a knot of reduced rational rank below five.
[Bhat–Li–Ye, Theorem 1.4](https://arxiv.org/html/2512.24206v1) ·
[Kotelskiy–Watson–Zibrowius, Proposition 9.3](https://arxiv.org/abs/1910.14584) ·
[Gujral–Wang, Lemma 3](https://arxiv.org/html/2310.06163v1)

[Lean](../Proofs/KhovanovRankFiveInstanton.lean) checks the finite
grading argument and the rank deductions. The geometric classification,
gradings, and rank formulas are explicit hypotheses. The kernel replay
and axiom audit passed with the pinned toolchain.
