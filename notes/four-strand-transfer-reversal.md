# Reversal forced by a pair of Jones-one transfers

Suppose \(\beta\) and \(u^m\beta\), \(m\ne0\), are four-braids
closing to knots with Jones polynomial one, where \(u=ca^{-1}\)
as in [outer transfers](four-strand-outer-transfers.md). Denote
the generic standard Burau matrix of \(\beta\) by \(B\), in the
original column basis over \(\mathbb Z[y^{\pm1}]\), \(y=-t\).
Let \(A\) be the integral fold at \(y=1\), writing
\[
                       A=\begin{pmatrix}p&q\\r&s\end{pmatrix}.
\]
Write \(\operatorname{rev}\) for reading a braid backwards, keeping
the signs, and \(R(\beta)=\Delta\operatorname{rev}(\beta)\Delta^{-1}\).

**Theorem (paper proof).** Suppose \(r\ne0\).
There is a primitive integer polynomial \(P\) with \(P(0)\ne0\)
and an integer \(l\) such that

* \(P\) divides **both** \(B_{21},B_{23}\) as Laurent polynomials
  and is coprime over the rationals to its reciprocal,
* \(P(1)\mid r\), and
  \[
                 \frac{p-s}{r}=m+2l-4\frac{P'(1)}{P(1)} .           \tag{1}
  \]

In particular, suppose no irreducible nonreciprocal factor is shared
by those two entries. Then \(P=1\) can be taken, so the two integers
\(m,(p-s)/r\) have the same parity. Moreover the following two
braids have **equal generic Burau matrices**:
\[
           u^m\beta,\qquad
           a^l c^{l+m} R(\beta) (a^l c^{l+m})^{-1}.                \tag{2}
\]
If one assumes four-strand Burau faithfulness, (2) is a braid
equality. Thus the two knots are the same up to orientation.
Without that assumption any failure of the explicit braid equality
in (2) supplies a nonidentity Burau kernel element.

The matrix conclusion (2) under the same factor condition also
holds in the normalized translation case of the outer transfer
theorem (\(p(\beta)=a\) in the fold notation there and \(N=1\)).
Here \(r=0\) so (1) is omitted. In particular a pair containing
one unknot in that case, outside the standard families as braids,
would require a shared nonreciprocal factor or a failure of Burau
faithfulness. Indeed [the word test](four-strand-outer-transfers.md#a-word-test-for-the-only-possible-unknot)
permits only one unknot.

## A three-dimensional symmetry

Work in the [disk basis](four-strand-outer-transfers.md#recovering-the-matrix-from-the-two-zeros).
In this note put
\[
 S=y+1+y^{-1},\quad d=S^2/(1-S^2),\quad H=\operatorname{diag}(1,1,d),
 \quad J=\begin{pmatrix}0&1&0\\1&0&0\\0&0&1\end{pmatrix}.
\]
Use \(f^*=f(1/y)\) on entries. Both of the following facts matter.

1. For a braid matrix \(Y\) in this basis,
   \(Y^{-1}=H^{-1}(Y^*)^tH\).
2. The matrix of its reversal is \(Y^\tau=K_0^{-1}Y^tK_0\),
   using **ordinary** transpose and \(K_0=\operatorname{diag}(1,1,yd)\).

To see the second assertion, in the original basis multiply
the [Burau form matrix \(G\)](four-strand-burau-lattice.md) on
the left by \(\operatorname{diag}(1,-y^{-1},y^{-2})\) and divide
by \(1-y\). This gives a symmetric matrix \(K\).
Every generator equals \(I-e_i e_i^tG\), so is self-adjoint
for \(K\) by ordinary transpose. Changing basis by bilinear
congruence gives \(K_0\), by substitution of the three disk vectors.
For the first assertion the Hermitian congruence uses \(G/(1-y)\).
It gives \(H\). In fact for the basis matrix \(C\)
we have
\(\operatorname{diag}(1,1,y)(C^*)^t=C^t\operatorname{diag}(1,-y^{-1},y^{-2})\),
as is seen from the columns
\[
            e_1,\quad -y e_3,\quad
          \kappa(1,1-y,-y)^t,\qquad
          \kappa=\frac{S y^2}{(1+y)(1+y^2)} .
\]

Let \(Y=C^{-1}BC\) and put \(Q=a^{-m}YJ\), using letters also
for matrices in this basis. Since \(J\) represents the half twist
up to a unitary scalar, \(Q\) still preserves the Hermitian form.
The [two-value equation](four-strand-outer-transfers.md#the-second-value-and-the-fold)
says exactly that \(Q_{12}=Q_{21}\).
These entries agree also in the inverse, so the cofactor formula
gives
\[
                      Q_{13}Q_{32}=Q_{23}Q_{31}.                    \tag{3}
\]
Suppose at least one of \(Q_{31},Q_{32}\) is nonzero. There is
a unique rational function \(z\) with
\[
                   Q_{i3}=zydQ_{3i}\qquad(i=1,2).
\]
It has norm one. Indeed comparing the last column and row norm
equations gives
\[
           (z^*z-1)d^2\big(Q_{31}^*Q_{31}+Q_{32}^*Q_{32}\big)=0 .
\]
The sum is nonzero by evaluation on the unit circle away from
finitely many zeros and poles. Set \(D=\operatorname{diag}(z,z,1)\).
Equation (3) and symmetry of the upper block now give
\[
        Q=D Q^\tau D^{-1},\qquad
        u^m Y=(c^m D)\,(JY^\tau J)\,(c^m D)^{-1}.                  \tag{4}
\]
The second formula follows by substituting \(Q=a^{-m}YJ\) and
using \(JaJ=c\). In particular there is a rational diagonal
conjugator before imposing any common factor restriction.

## Denominators and the shear at one

In terms of the original entries,
\[
              (Q_{31},Q_{32})
              =\frac{(-y B_{23}, B_{21})}{\kappa(1-y)}.             \tag{5}
\]
For \(r\ne0\) the numerator at 1 is \((r,r)\), by the integral
quotient \((x_1-x_3,x_2)\). The leading part of \(Q_{13}\) is
\(-2\kappa(1)r/(1-y)\), from projecting the image of the last
basis vector onto the first. Since \(\kappa(1)=3/4\) and
\(d(1)=-9/8\), it follows that \(z(1)=1\).
In the normalized translation case, \(Y(1)=V(1)\) from the outer
transfer calculation. The entries \(Q_{13}(1)=-3\),
\(Q_{31}(1)=3-1/3\) give the same conclusion.

Take \(P\) to be the primitive polynomial of the nonzero finite
poles of \(z\), with multiplicity. Since \(zz^*=1\), it has no
common root with its reciprocal. Each finite nonzero pole of
an entry of \(Q\), or zero or pole of \(d,\kappa\) away from zero,
lies on the circle. Thus (5) and \(zydQ_{3i}=Q_{i3}\) force \(P\)
to divide both original entries by Gauss's lemma. The norm and
\(z(1)=1\) give
\[
                        z=y^l P(1/y)/P(y).
\]
With no shared nonreciprocal factor we have \(z=y^l\) and
\(D=(ac)^l\), proving (2) by (4).

Finally, even for nonconstant \(P\), the conjugator \(D\) in the
original basis has a regular limit at 1. Its action there on the
integral quotient, now allowing rational entries, is an upper
shear of parameter \(2z'(1)\). Indeed, before taking the limit it
adds \(z-1\) times the sum of the two outer projections to the
identity. Their contribution to \(x_1-x_3\) before scaling is
\[
                     x_1-x_3-\frac{1+y}{1-y}x_2 .
\]
The second coordinate is unchanged. Folding \(c^m\) adds \(m\)
to the shear. The integral fold of \(R(\beta)\) is
\(\left(\begin{smallmatrix}s&q\\r&p\end{smallmatrix}\right)\):
interchanging the diagonal entries is an anti-automorphism fixing
both three-braid generator matrices, and \(\Delta\) folds centrally.
Conjugating by the shear in (4) gives \(p=s+(m+2z'(1))r\).
Differentiation proves (1).

For the knot statement after (2), a half turn in space reverses
the braid direction and the order of the four strands, preserving
crossing signs. On the closure it realizes \(R\) up to reversing
orientation. Conjugation does not affect the closure.

## A check requiring no change of basis

Put \((x,h,w)^t=B(1,1-y,-y)^t\).
Since \(\kappa^2/(yd)=-y/(1+y^2)\), the two equations for \(z\)
simplify to
\[
 \begin{split}
          (1-y)x-h&=y^m z (1+y^2) B_{23},\\
          (1-y)w+yh&=z (1+y^2) B_{21}.
 \end{split}
\]
The [transfer self-test](../scripts/four-strand-outer-transfers.py)
checks both identities as Laurent polynomials with denominators
cleared, including the pair \(a c^{-1}b,\ c a^{-1}b\).

In fact for \(r\ne0\) the entire argument only needs equality
of the two Jones polynomials for knot closures. A nontrivial
denominator really can occur with that weaker hypothesis.
Let \(X=b(ac)b^{-2}(ac)^2 b\), \(\beta=aX\) and \(m=1\).
The permutation of \(X\) is \((13)(24)\). Since \(X\) commutes
with \(\Delta\), the two knots are conjugate via \(\Delta\).
Direct multiplication gives
\[
 A=\begin{pmatrix}-7&9\\10&-13\end{pmatrix},\qquad
 B_{21}=(1+y)P,\qquad P=1+y+2y^2+y^3,\quad l=3 .
\]
The self-test checks the identities above and (1) with these
parameters. In particular \((p-s)/r=3/5\) rules out a monomial
conjugator in (4). The common Jones polynomial here is nonunit
by the [writhe theorem](four-strand-fifth-axis.md) since the
writhe is seven.
