# The rank of Lee's deviating subgroup

This is a short group-theoretic observation prompted by the
[rank-one closing braid problem](jones-rank-one-farey.md).
It does not require the tangle results or an identification of
the two unitary groups.

**Proposition (paper proof).** The deviating subgroup \(F\) of
Donsung Lee, [*Salter's question on the image of the Burau representation of \(B_3\)*, v3](https://arxiv.org/abs/2405.16607v3),
is free of countably infinite rank. This is
[Conjecture 5.7 in that version](https://arxiv.org/pdf/2405.16607v3#page=32).
The deduction below uses results in the same paper. No priority
claim is intended.

Keep Lee's variable \(t\), and take **projective** classes throughout.
By [Theorem 3.17 and its proof](https://arxiv.org/pdf/2405.16607v3#page=15),
\(F\) is the kernel of the split homomorphism
\(\epsilon:\bar\phi(\mathcal B)\to\mathrm{PSL}_2(\mathbb Z)\)
and the projectivized braid image gives a section. In particular
\(F\) is normalized by \(s=\bar\phi(\beta(\sigma_2))\).
By [equations (19) and (20)](https://arxiv.org/pdf/2405.16607v3#page=10),
\[
          s=[\operatorname{diag}(1,-t)],\qquad
          \epsilon(s)=
               \left[\begin{pmatrix}1&0\\1&1\end{pmatrix}\right].
\]
The important point is that \(s^{-2}\) belongs to the **same free
group** as \(F\). Indeed
\[
           s^{-2}=[\operatorname{diag}(t,t^{-1})]=g[0]
\]
in [Definition 4.8](https://arxiv.org/pdf/2405.16607v3#page=20).
Lee's quaternionic group \(\mathcal Q\) is free by Theorem 4.9 and
contains \(F\) as used in Corollary 4.11 on that page.
Also \(F\ne1\) by [the proof of Theorem 1.1](https://arxiv.org/pdf/2405.16607v3#page=32).

Consequently \(J=\langle F,s^{-2}\rangle\) is a subgroup of a
countable free group. It has nontrivial normal subgroup \(F\)
of infinite index, since \(\epsilon(s^{-2})\) has infinite order.
Here only the subgroup \(J\) needs to be in both ambient groups.
There is no need for the whole braid section to belong to
\(\mathcal Q\), or for \(F\) to be normal in \(\mathcal Q\).

For completeness, \(J\) is free by the covering graph of a rose,
as is \(F\). In the covering of a rose for a free basis of \(J\)
corresponding to \(F\), take a nonempty cyclically reduced word
in \(F\). It exists by normality and removal of conjugating letters.
Its path closes at **every** vertex, again by normality. There
are infinitely many vertices by the index calculation. A finitely
generated subgroup would have a finite union of based generator
loops containing every reduced based loop, by reduction of
concatenations. This finite subgraph also contains every cyclically
reduced closed path anywhere in the cover: take a shortest path
from the base to the closed path, follow that loop and return.
There is no cancellation at the two joins by shortest distance.
Thus finite generation is impossible. Countability now proves
the proposition.

In fact the cyclic symmetry yields a more precise description.
If one takes a basis of \(J\) with one element mapping to 1 in
\(J/F\simeq\mathbb Z\) and the remaining set \(X\) mapping to 0,
the covering graph is a line with an \(X\)-rose at each integer.
Such a basis exists by applying the Euclidean algorithm on a
finite subset mapping onto \(\mathbb Z\) and then multiplying
each remaining generator by a suitable power of the chosen one.
Hence \(F\) has a free basis indexed by \(\mathbb Z\times X\)
and its abelianization is a nonzero free module over
\(\mathbb Z[z,z^{-1}]\) with \(z\) acting by conjugation by
\(s^{-2}\). The action on abelianization is independent of the
choice of lift of 1.
