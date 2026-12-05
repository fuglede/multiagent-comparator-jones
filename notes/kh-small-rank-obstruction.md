# Low-rank instanton obstruction

The reduced Khovanov rank bounds the reduced singular instanton
rank of the mirror over the rationals. The latter rank is invariant
under mirroring and agrees with the rank of the instanton knot
homology used in the classification. The Alexander Euler
characteristic at one gives odd rank. Genus detection excludes
instanton rank one for a nontrivial knot, and rank three identifies
a trefoil, whose Jones polynomial is nonunit.
[Kronheimer–Mrowka, Propositions 1.2 and 1.4](https://arxiv.org/abs/1005.4346)
[Baldwin–Sivek, Theorem 1.6](https://arxiv.org/abs/1801.07634)
[Baldwin–Sivek, Proposition 2.3](https://arxiv.org/abs/2211.03743)

The unit Jones condition gives determinant one by specialization
at minus one in the usual Jones variable. The three rank-five
alternatives are Alexander polynomial one, the figure eight, and
an instanton L-space knot up to reflection with Alexander support
in degrees `±g`, `±(g - 1)`, and zero. The figure eight has
determinant five. In the last case, write the outer, inner, and central
coefficients as `a`, `b`, and `c`, each of absolute value one. The
normalization `c + 2a + 2b = 1` forces `c = 1` and `b = -a`. The
adjacent positive degrees have opposite parity, so the value at minus
one is `1 + 4a * (-1)^g`. Its absolute value is three or five for either
leading sign.
[Baldwin–Sivek, Lemma 2.1 and Proposition 2.4](https://arxiv.org/abs/2211.03743)
[Li–Ye, Theorem 1.9](https://arxiv.org/abs/2107.11005)

The Lean proof derives odd total rank from the signed Euler
characteristic at one and rules out the rank-three branch from the
trefoil classification. For the latter, both signed trefoil braids fail
the finite unit-Jones check, and Jones coefficients are Markov invariant.
The finite specialization uses the existing coefficient support interval.
Only the coefficient in degree zero contributes when Jones is one.
`fiveTermAlexander_determinant` checks the other specialization directly
from the three signed coefficients and their normalization.

The geometric hypotheses in `rank_five_case_of_instanton_classification`
are the identification and Euler characteristic of the instanton ranks,
the rank-one and rank-three classifications, the page rank balance over
the rationals, the identification of the knot determinant with the
absolute Jones value at minus one, and the rank-five Alexander
classification. Each page differential of rank `r` decreases total rank
by `2 * r`. At reduced Khovanov rank five, the two endpoint ranks agree.
The sum of the losses is zero and every page differential vanishes.
