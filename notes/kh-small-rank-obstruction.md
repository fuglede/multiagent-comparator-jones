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
determinant five. In the last case the coefficients alternate and
are fixed by normalization at one, so the value at minus one is
`1 + 4 * (-1)^g`. Its absolute value is five or three.
[Baldwin–Sivek, Lemma 2.1 and Proposition 2.4](https://arxiv.org/abs/2211.03743)
[Li–Ye, Theorem 1.9](https://arxiv.org/abs/2107.11005)

The Lean statements take odd rank, the rank-one and rank-three
detection implications, the rank inequality or page rank balance,
the determinant specialization, and the rank-five alternatives
as hypotheses. Each differential of rank `r` decreases the
total rank by `2 * r`. If both endpoint ranks are five, the
sum of these losses is zero and every page differential vanishes.
