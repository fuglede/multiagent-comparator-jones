# Finiteness at any bounded arc intersection number

For a four-braid \(\beta\) let \(i(\beta)\) be the minimum, over
embedded arcs between distinct punctures, of the minimal number of
interior intersections of the arc and its image. The minimum uses
isotopy relative to the punctures. Common endpoints do not count.

**Theorem (paper proof).** For every integer \(k\), among four-braids
with knot closure, Jones polynomial one and \(i(\beta)\le k\), there
are only finitely many reduced Burau matrices **up to conjugation by
Burau matrices of braids**. This assertion is unconditional.

Under four-strand Burau faithfulness there are consequently only
finitely many braid conjugacy classes, hence only finitely many knots,
at any such bound. As in the [half-twist discussion](four-strand-half-twist-fold.md),
we keep the faithfulness claim separate. The [detection result for
\(k=1\)](four-strand-shared-crossing.md) needs no such assumption.
The [converse](four-strand-bounded-arcs-converse.md) shows that
finiteness of **braid classes** at every bound would itself imply
faithfulness, even if required just for the half-twist fold.

This is a finiteness statement with \(k\) fixed. It supplies neither
a universal bound on \(i(\beta)\) nor detection for every \(k\).
The proof uses no enumeration.
An [effective version](four-strand-arc-algorithm.md) recovers a
finite list of representatives for each fixed placement. It includes
code for recognizing stabilizer words and computing degree bounds.

## Normalize the pair and bound the fold

There are finitely many placements of two arcs meeting at most
\(k\) times, up to homeomorphism of the punctured disk. Record the
finite graph with its two marked paths and cyclic orders, the boundary
circles of a regular neighborhood lying in each complementary region,
the outer boundary, and the remaining punctures in each region.
This data suffices by extending homeomorphisms across planar regions.
The permutation is a four-cycle, so the endpoint sets are distinct.

Fix one placement with first arc the standard arc of \(a=\sigma_1\).
Fix a braid \(g\) mapping that arc to the other. The
[disk stabilizer](four-strand-one-pair.md#the-disk-stabilizer)
description gives, after conjugation,
\[
 \beta=g a^h W(c,\omega),\quad b=\sigma_2,\quad c=\sigma_3,\quad
 \omega=b a^2 b,\quad U=c\omega .
\]
Let \(M,n\) be the exponent sums of \(\omega,c\) in \(W\). For the
fold \(p\) putting \(c=a\), and \(Z=(ab)^3\),
\[
    p(\beta)=Z^M p(g)a^d,\qquad d=w-w(g)-6M ,
\]
where \(w\) is the writhe of \(\beta\).

Both \(w\) and \(M\) have finitely many possibilities. Indeed
\(|w|\le5\) by [unitarity](four-strand-unitary-obstruction.md).
In the projective fold \(C_2*C_3\) use \(X=aba,\ Y=ab\).
On reduced words let \(\rho\) count \(Y^{-1}\) minus \(Y\).
Its defect under multiplication is at most three, since cancellation
preserves the count and at most one pair of syllables merges.
Conjugation therefore changes it by at most six. We have
\(a=Y^{-1}X,\ b^{-1}=YX\). On a cyclically reduced hyperbolic
fold in alternating form the count is \(w-6m\), with
\(|2m-w|=1\) by the [signature restriction](four-strand-folded-signature.md#the-signature-fixes-the-center-up-to-two-choices).
Thus its absolute value is at most thirteen. The
[remaining folded types](four-strand-unitary-obstruction.md#the-other-folded-images)
are bounded as well, by five in cyclic form. Consequently
\[
                  |\rho(p(g))+d|\le 13+6+3 .
\]
Fix \(w,M\) henceforth. The fold is fixed and the
[Jones equation](four-strand-trace-formula.md) specifies the standard
trace \(T\).

## A nonzero arc pairing has bounded shift

Use the unitary form \(\langle\ ,\ \rangle\) with matrix
\(G/(1+t)\) from the [Gram calculation](four-strand-shared-crossing.md#an-integral-norm-determined-by-one-pairing),
over \(\mathbb Q(t)\) with star \(t\mapsto t^{-1}\). Put \(y=-t\),
\(x=e_1\), denote the matrix of \(g\) by \(G_g\), and write
\(B\) for the matrix of \(\beta\). Then
\[
 Bx=(-1)^M y^L G_g x,\quad L=h+M,\qquad
 H=(1+t)\langle x,Bx\rangle=(-1)^M y^L H_g .
\]
We prove that \(L\) is bounded whenever \(H_g\ne0\). This part
also works for four distinct endpoints, where \(H_g(1)=0\) in
the \(t\) variable.

Suppose there were a sequence with \(|L|\to\infty\). On the unit
circle let \(s=t+t^{-1},\ d_0=(-t)^w,\ A=\langle x,Bx\rangle\)
and \(J=\langle x,B^2x\rangle\). The Gram calculation gives
\[
 J=T A-d_0\overline T+d_0\overline A,\qquad
 F=(1-|A|^2)^2-|J-A^2|^2
   =\frac{s}{s+2}\left|\det[x,Bx,B^2x]\right|^2 .              \tag{1}
\]
At each fixed \(t\ne-1\) with \(s\ne0\), the sign condition
\(sF\ge0\) must hold for **every** phase of \(A\) of radius
\(r=|H_g(t)/(1+t)|\). Indeed one can perturb the argument of
\(t\) by at most \(\pi/|L|\) to prescribe the phase of
\((-1)^M y^L\), and then pass to the limit. The functions \(H_g,T\)
are fixed throughout.

Averaging \(F\) over these phases gives
\(1-|T|^2-(3+|T|^2)r^2\). Thus for \(s>0\),
\[
                 (3+|T|^2)r^2\le 1-|T|^2.                    \tag{2}
\]
In particular \(H_g(1)=0\) since \(T(1)=-1\). Also
\(H_g(-1)=0\). Otherwise \(r\) tends to infinity near \(-1\)
and the expansion of \(F\) starts with
\(2\Re(\overline{d_0}A^3)+O(r^2)\), uniformly since \(T\) stays
bounded. Choosing a phase with positive cubic term contradicts
\(F\le0\) there.

At minus one, \(H(-1)\) is the negative lower left entry of the
[folded integral matrix](four-strand-arc-pairing.md#the-exact-minimum-at-minus-one).
A triangular determinant-one matrix is a signed upper shear. As
\(B_3/\langle Z\rangle=\mathrm{PSL}_2(\mathbb Z)\), the fold is
\(Z^m a^e\). Projective identity is excluded by odd writhe. Mirror
if necessary to make \(w>0\), reflecting the fixed placement and
negating the unbounded shift. The [parabolic table](four-strand-one-pair.md#the-disk-stabilizer)
gives \(T=-t^2\) or \(w=1,\ T=1-s\). The first would force
\(H_g=0\) by (2).

In the second case \(P=H_g/(1+t)\) is integral Laurent, with
\(P(1)=0\). For \(s\ge0\), (2) gives \(r=|P|\le1/\sqrt3\).
For \(s<0\), take \(A=r\) real. Then
\[
       J-A^2=(1-s-r)(r-d_0),\qquad |r-d_0|^2=r^2+sr+1 .
\]
The radius cannot reach \(3/2\). At that value, writing \(z=-s-1/2\),
\[
   |J-A^2|^2=z^2(5/2-3z/2)\le250/243 <25/16=(1-r^2)^2 .
\]
The maximum on \([-1/2,3/2]\) occurs at \(10/9\) by differentiation.
This would contradict \(F\le0\). By continuity \(r\le3/2\) on the
other semicircle, including \(-1\). Parseval now bounds the sum
of the squared coefficients of \(P\) by
\[
                     \tfrac12(1/3+9/4)=31/24<2 .
\]
A nonzero integral Laurent polynomial vanishing at one has at least
two nonzero coefficients. This contradiction proves the shift bound.

## A degree lemma for the disk stabilizer

We need to know which rational lines can repeatedly lose degree
under the stabilizer action. Work in \(V=x^\perp\) with the
[usual plane basis and matrices](four-strand-shared-crossing.md#the-span-counts-an-open-word)
\[
 C=\begin{pmatrix}y&0\\0&1\end{pmatrix},\qquad
 R=\begin{pmatrix}s_0&-(1+y)(1+y^2)\\
               (1+y)/y^2&-s_0\end{pmatrix},\quad
 s_0=y+1+y^{-1}.
\]
Write \(\Gamma=\langle C,R\rangle,\ \Omega=C^{-1}R\).
These preserve the restricted form, since they are the actions
of \(c,U,\omega\) up to unit monomials.

At infinity rescale coordinates by \(D=\operatorname{diag}(y^{-2},1)\)
and put
\[
 b_\infty(v)=\max_i\deg_y(Dv)_i,\qquad
 b_\infty(S)=\max_{ij}\deg_y(DSD^{-1})_{ij}.
\]
Use degree of numerator minus degree of denominator, with
\(\deg 0=-\infty\).

**Lemma.** For a fixed nonzero rational column \(v\), if
\[
 b_\infty(S)+b_\infty(v)-b_\infty(Sv)
\]
is unbounded for \(S\in\Gamma\), then the line of \(v\) is a
\(\Gamma\)-translate of an eigenline of \(C\) or \(\Omega\).

**Proof.** Multiply \(v\) by a common denominator to put it in
\(\mathbb Z[y^{\pm1}]^2\). This leaves the difference unchanged.
If a coordinate is zero the conclusion already holds.
Reduce each word by \(R^2=1\) and combining powers of \(C\).
At infinity
\[
 DRD^{-1}=(y+1)
 \begin{pmatrix}1&-1\\1&-1\end{pmatrix}+O(y^{-1}).             \tag{3}
\]
If \(R\) receives a column with a unique highest coordinate, or
with unequal leading coefficients at equal degree, it increases
the maximum degree by one and leaves both coordinates tied in
degree. Every subsequent internal \(C^i\), \(i\ne0\), separates
their degrees again. Thus in this situation there is no further
loss at any remaining letter. Here we may bound the matrix degree
above by summing the separate costs \(1\) for \(R\) and
\(\max(i,0)\) for \(C^i\).

For an input with both coordinates nonzero, the initial power
\(C^q\) on the right can lose at most the absolute difference
of the two degrees, uniformly in \(q\). Unbounded loss therefore
forces the unique \(q\) tying the two degrees, and equal leading
coefficients there. Replace \(v\) by \(v'=R C^q v\) and remove
this suffix. The remaining words still have unbounded loss on
\(v'\), by subadditivity of matrix degree. If either coordinate
has vanished, the original line is a translate of a coordinate
line. Otherwise the two degrees after this step **must differ**,
since the next power is internal and nonzero in all words with
another \(R\). A lone remaining power cannot give unbounded loss.
In particular the next forced exponent is nonzero.

This iteration cannot keep producing new lines. For the other
place put \(b_0(v)=\max(\deg_{1/y}(v_1/y),\deg_{1/y}v_2)\).
Both places give matrix degree one to the correspondingly rescaled
\(R\). At the tied step write \(H=\deg_y v_2\). The leading
degree \(H+1\) cancels in (3). At degree \(H\) the two resulting
coefficients agree, also by (3), so they must both vanish since
the output degrees differ. Consequently
\[
\begin{aligned}
 b_\infty(v')&\le H-1,\\
 b_0(v')&\le 1+\max\big(\deg_{1/y}(v_1/y)-q,\deg_{1/y}v_2\big),\\
 b_\infty(v')+b_0(v')&\le b_\infty(v)+b_0(v).
\end{aligned}
\]
The last step uses \(H-q=\deg_y(v_1/y^2)\).
Normalize after each step by a monomial so that \(b_\infty=0\).
The coordinate exponents now stay in a fixed finite interval.
The coefficients are bounded as well. At each point of a small
circle arc about \(t=1\), the preserved Hermitian form is positive
definite, and every normalizing monomial has modulus one. Thus
each coordinate is bounded at any fixed collection of points there.
Use as many distinct points as exponents in the interval and invert
the Vandermonde matrix. The coefficients are integers, so only
finitely many normalized columns occur.

In an infinite iteration some column repeats past the first step.
It is an eigenvector of a word
\(R C^{i_r}\cdots R C^{i_1}\) with all \(i_j\ne0\), \(r\ge1\),
and eigenvalue a monomial. The determinant is a signed monomial,
so the trace is a sum of two signed monomials. The
[cyclic degree count](four-strand-one-pair.md#two-degree-counts)
gives span at least \(3r\) and next coefficient zero. Hence every
\(|i_j|=1\). For \(r\ge2\) the
[third coefficient](four-strand-crossing-arc.md#a-forbidden-string-of-four-coefficients)
is, up to leading sign, minus half the number of cyclic sign changes.
It too is zero. Thus all signs agree. Finally \(RC=\Omega^{-1}\)
and \(RC^{-1}=C\Omega C^{-1}\), and \(\Omega\) has eigenvalues
\(t,t^{-2}\) with distinct powers. This proves the lemma.

**Consequence.** For either line of any such orthogonal pair in
\(V\), the transformation fixing \(x\) and one plane line and
multiplying the other by \(y^6\) is projectively a braid matrix.
Indeed for coordinate lines use \(c^6\) or \((ac)^{-6}\).
For the \(\Omega\)-lines, \(Z=a^2\omega\) acts by \(t^3\)
on \(x\) and by \(t^3,1\) on the two lines. Use
\((Za^{-3})^2\) or \(Z^{-2}\). The translates lift by conjugating
with the stabilizer word for the corresponding element of \(\Gamma\).
Here and below a common scalar is immaterial for conjugation.

## Only one monomial freedom remains

For \(H_g\ne0\) pass to a fixed \(L\) by the shift bound and set
\(B'=B\). For \(H_g=0\) set
\[
                B'=B_{a^L} B B_{a^{-L}} .
\]
In this case \(G_g x\in V\), so \(B'x=(-1)^M G_g x\).
In both cases \(z=B'x\) is now fixed and the normalization is
by braid conjugation.

The plane \(P=\langle x,z\rangle_{\mathbb Q(t)}\) has dimension
two and is nondegenerate. Indeed at \(t=1\) these are roots of
the permutation representation with distinct endpoint sets and
the form is positive definite. Write \(v=z-x\langle x,z\rangle\)
and choose any nonzero rational \(u\in P^\perp\). Then \(v,u\)
are an orthogonal basis of \(V\). Each has nonzero norm by
positive definiteness on an arc, clearing poles if necessary.
The projection of \(B'z\) to \(P\) is fixed. Its pairings with
\(x,z\) are prescribed respectively by (1) and by unitarity.
Also
\[
              f=\det[x,z,B'z]\in\mathbb Z[y^{\pm1}]
\]
has fixed product \(ff^*\) by (1), now applied to \(B'\).
If the product vanishes then \(B'z\) belongs to \(P\), the action
on \(P\) is fixed, and the determinant fixes the action on its
orthogonal complement. There is only one possible \(B'\).

Otherwise the nonzero factors \(f\) have finitely many possibilities
up to powers of \(y\). Their span and sum of squared coefficients
are fixed by the degree and constant coefficient of \(ff^*\).
Fix one such class and a representative solution \(B'_0\).
Every other \(f\) is \(y^j f_0\) for some integer \(j\). Let \(Q_j\)
fix \(P\) pointwise and scale \(u\) by \(y^j\). Then
\[
                        B'_j=Q_j B'_0 Q_j^{-1}.                 \tag{4}
\]
Indeed \(Q_j\) carries the three columns for \(B'_0\) to those for
\(B'_j\), using the prescribed projection and the determinant.
They are a basis and the characteristic polynomial
\(\lambda^3-T\lambda^2+d_0 T^*\lambda-d_0\) specifies the action
on its last column by Cayley–Hamilton.

## Unbounded powers give a braid conjugator

If only finitely many \(j\) in (4) occur we are done. Otherwise
pass to a sequence tending to positive or negative infinity.
For each original \(B\) the matrix
\[
                S=t^{-2M}(G_g^{-1}B)|_V
\]
belongs to \(\Gamma\). We show that the degree lemma applies
to \(u\) or \(v\).

First suppose \(H_g\ne0\). Then \(B=B'_j\). In the basis
\(x,v,u\), the coefficient from \(v\) to \(u\) for \(B'_0\)
is nonzero since \(f_0\ne0\). Also the projection of \(B'_0 u\)
to \(P\) is nonzero. Otherwise it preserves \(P^\perp\) and
hence \(P\). Thus by (4) the difference between the infinity
degrees of \(S v\) and \(S u\) grows without bound in absolute value. As
\(j\to+\infty\), the first has degree \(j+O(1)\), the second
bounded above. As \(j\to-\infty\), the second has degree
\(-j+O(1)\), the first bounded above. Fixed rational changes
of basis affect degrees by bounded amounts by subadditivity
in both directions.

For \(H_g=0\) we have \(z=v\) and may have to undo a different
normalization for each \(j\). In the basis \(x,v,u\) write
\[
        B'_j v=A x+y^j C_0 u,\qquad
        B'_j u=y^{-j} B_0 x+D u .
\]
Both columns are orthogonal to \(v=B'_j x\).
The four coefficients are nonzero. The off-diagonal ones
\(C_0,B_0\) are nonzero as above, and \(A=-d_0 T^*,\ D=T\)
by (1) and the trace, with \(T(1)=-1\).
Undoing the conjugation by \(a^L\) multiplies the \(x\) components
of these columns by \(y^{-L}\), leaving the \(u\) components alone.
Consequently
\[
 \begin{aligned}
 b_\infty(Sv)-b_\infty(Su)
    &=\max(-L,j)-\max(-L-j,0)+O(1)\\
    &=j+O(1)
 \end{aligned}
\]
uniformly even for varying \(L\).

In either case \(b_\infty(S)\) is at least the larger column degree
minus a fixed constant. The smaller column has unbounded loss.
The lemma shows that \(u,v\) are the two eigenlines of a conjugate
of \(C\) or \(\Omega\), since the eigenlines are orthogonal.
Its consequence realizes \(Q_6\) projectively by a braid.
All matrices in (4) in the same residue class modulo six are now
braid-conjugate. The normalization from \(B\) to \(B'\) was also
by braids. This proves the theorem.
