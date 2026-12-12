# The exceptional cube class has a norm and a primitivity test

This treats the remaining row of the [cube classification](four-strand-cube-classes.md),
at writhe three with folded matrix \(-I\) at \(y=\omega\).
Write \(N=\langle\!\langle a^3\rangle\!\rangle\) and use the
[conjugacy coordinates](four-strand-cube-abelian.md#the-row-with-scalar-folded-matrix)
in \(B_4/[N,N]\). Fix the class of a braid agreeing with the
unknot through first order. Its coordinates are four pairs \((f_i,h_i)\)
up to even permutation, with
\[
                  \sum f_i=0,\qquad \sum h_i=3 .
\]
Put \(F=f+h,\ d=h-2f=F-3f\) and define
\[
 c_0=\gcd_{i,j}(f_i-f_j,h_i-h_j),\qquad c_d=\gcd_{i,j}(d_i-d_j).
\]
Both gcds are odd positive integers since \(\sum h_i=\sum d_i=3\).
For a knot closure, precision \(m\) means
\((y^2+y+1)^m\mid V(-y)-1\).

**Theorem (paper proof with a Laurent coefficient certificate).**
Among four-braids in the specified quotient conjugacy class we have
the following exact alternatives.

* Precision three is possible if and only if
  \(\boxed{\|d\|^2=\|F\|^2}\), using the ordinary sum of four squares.
* Precision four is possible if and only if this norm equality
  holds and \(\boxed{c_0=1}\). Under these two conditions,
  **every finite precision is possible**.
* With the norm equality and \(c_d=1\), one can additionally
  keep the **exact folded three-braid** of any starting representative.

All existence assertions give knot closures. The word can depend on
the precision. For example \(f=0,\ h=(0,0,0,3)\) satisfies the
norm equality but fails at precision four. With
\(f=0,\ h=(1,1,1,0)\), all finite precisions are possible even
with fixed fold. Taking the [other four rows](four-strand-cube-lifting.md)
into account, this decides which conjugacy classes in \(B_4/[N,N]\)
can lift to arbitrarily high finite precision at this root for the
three candidate writhes after mirroring. The theorem does not decide
existence of a single word with Jones one.

## Coordinates and integral coefficients

Use \(u=y+1+y^{-1},\ y=-t,\ \omega^2+\omega+1=0\).
The involution \(y\mapsto y^{-1}\) fixes \(u\). Every integral
Laurent polynomial is uniquely \(A(u)+y B(u)\) with integral
polynomials \(A,B\), by \(y^2=(u-1)y-1\) and the involution.
The \(u\)-adic precision is the same as for \(y^2+y+1\).

Let \(M,R\) denote the standard dimension-three and folded
dimension-two matrices, \(T,U\) their traces. With the
[trace notation](four-strand-cube-lifting.md#how-large-a-correction-is-necessary),
define
\[
 G=\frac{\mathcal F-\mathcal T_3}{(1-y)(2-u)}
   =\frac{T-y+U/(2-u)}{1-y}
   =\sum_{j\ge0} (A_j+y B_j) u^j .                                      \tag{1}
\]
The universal divisibility there makes \(G\) integral even for
words without knot closure. For knots, matching through precision
\(m\) is equivalent to \(u^m\mid G\), since the extra factors are
coprime to \(u\) over the rationals. Our starting conditions give
\(A_0=B_0=A_1=B_1=0\).

Write \(Z=(ab)^3,\ b_*=Z(abc)^{-4}\), and take
\(g_i=1,ab,b,b^{-1}\) in that order. Use the representative
\[
  \beta_0 =
  \left(\prod_i (g_i a g_i^{-1})^{3 f_i}\right)
  \left(\prod_i (g_i c g_i^{-1})^{3 h_i}\right)b_* .                     \tag{2}
\]
The four folded labels are distinct. These are fixed and moving
reflections respectively, as checked by the
[certificate](../scripts/four-strand-cube-scalar.py).
After conjugation, every lift differs from (2) by left multiplication
by an element of \([N,N]\).

## Two coefficients controlled by one leading matrix

Use subscript zero for evaluation at \(y=\omega\), and prime for
differentiation in \(u\) there, so \(y'=y/(y-y^{-1})\) at that point.
We have
\[
                        M_0^2=\omega I,\qquad R_0=-I.
\]
Indeed on the plane of the first two coordinates \(Z\) acts by
\(-y^3\), and on the complementary fixed line by 1. The four-strand
full twist acts by \(y^4\), and \(p(b_*)=Z^{-1}\).

Let \(q\ge2\). Prepend an element of \(\gamma_q N\), the \(q\)-th
lower central subgroup of \(N\), so the two multiplying matrices start as
\(I+u^q E,\ I+u^q L\) respectively, with \(E,L\) evaluated at the root.
They have determinant one, so \(E,L\) are traceless.
We claim that the changes satisfy
\[
 \Delta B_q=0,\qquad
 \Delta A_q=\frac{\operatorname{tr}(E M_0)}{1-\omega},                    \tag{3}
\]
\[
 \Delta B_{q+1}=
 \frac{\operatorname{tr}(E K)+(1+\omega^{-2})\operatorname{tr}(L R'_0)/2}
      {(1-\omega)(\omega-\omega^2)},\qquad
 K=(M-y M^{-1})'_0 .                                                    \tag{4}
\]
Here \(R'_0\) denotes the derivative at the root.

For the proof use trace reciprocity \(\bar T=\operatorname{tr}(M^{-1})\)
and \(\bar U=y^{-3}U\) from the invariant Hermitian forms, or the
[reciprocal trace calculation](four-strand-half-twist-fold.md#the-fourth-power).
If the actual multipliers are \(I+C,I+D\), the determinant
condition gives \(\operatorname{tr}D=O(u^{2q})\).
Hence \(\Delta U=\operatorname{tr}(D(R+I))+O(u^{2q})\).
Using \((I+C)^{-1}=I-C+O(u^{2q})\) gives
\[
 (1-y)(\Delta G-\overline{\Delta G})=
 \operatorname{tr}\big(C(M-yM^{-1})\big)
  +\frac{1+y^{-2}}{2-u}\operatorname{tr}\big(D(R+I)\big)+O(u^{2q}).
\]
Both matrix factors after \(C,D\) vanish at the root.
Since \(2q\ge q+2\), comparing orders \(q,q+1\) proves (3),(4)
using \(G-\bar G=(y-y^{-1})\sum B_j u^j\).
In particular \(B_2\) is independent of every commutator correction,
and the pair \((\Delta A_q,\Delta B_{q+1})\) depends only on
the leading matrices. It is additive in the correcting word.

## The norm and the congruence

For the representative (2), Laurent multiplication gives
\[
           2B_2=\sum_i f_i(2h_i-f_i)
                    =\frac{\|F\|^2-\|d\|^2}{3}.                        \tag{5}
\]
Thus the norm condition is necessary at precision three. To find the
additional obstruction use the functional
\[
                              J=A_2+4B_3 .
\]
We will show that every lift satisfies
\[
                           16 J\equiv 1\pmod{c_0}.                      \tag{6}
\]
Precision four therefore requires \(c_0=1\).

First consider (2) only. Both (5) and the following two facts are
checked by finite interpolation in the six variables
\(v=(f_1,f_2,f_3,h_1,h_2,h_3)\), with \(f_4,h_4\) set by the totals.

1. \(J(v)\) has coefficients in \(\mathbb Z[1/2]\).
2. \(J(0,0,0,n,n,n)=-3n^2+9n-5\).

Indeed modulo \(u^{k+1}\) a cube power contributes
\((I+u X)^n=\sum_{j=0}^k\binom nj u^j X^j\), also for negative
integers. Thus the coefficients of order \(k\) in (1) have total
degree at most \(k\) in \(v\), as both denominators are nonzero at
the root. The script checks (5) on the simplex of nonnegative inputs
of sum at most two, unisolvent by finite differences. For \(J\),
of degree at most three, the only possible factors of three in
denominators come from pure \(\binom{v_i}3\) in the multivariate
binomial basis, whose coefficients are integral by differences.
The script checks the six pure third differences vanish, and checks
the second fact at \(n=0,1,2,3\).

Modulo \(c_0\) the coordinates satisfy \(f_i=0,\ h_i=3/4\)
by their sums. Since \(c_0\) is odd, evaluation of the two facts
at \(n=3/4\) gives \(J=1/16\bmod c_0\).

### Independence of the lift in (6)

For any fixed commutator correction, (3),(4) show that
\(\Delta J\) is affine in \(v\), since the first matrix derivatives
are affine by the cube formula. This affine polynomial has integer
coefficients as its values at zero and the six unit vectors are
integers. We can therefore evaluate its residue by putting
\(f_i=0,\ h_i=3/4\) over the rationals, **before** reducing modulo
\(c_0\). This avoids division by three in modular arithmetic.

We compute the two derivatives for these rational coordinates.
Put \(\tau=\omega-\omega^2\), so \(\tau^2=-3\), and let
\(\Pi\) project to the first plane along the complementary line
of \(Z\) at the root. Then \(M_0=\omega^2(I-2\Pi)\).
The four fixed reflection projections \(P_i\) sum to \(2\Pi\).
Indeed they act on the plane as the four folded projections and
kill the complementary line. Their sum commutes with the two
generators on the plane and has trace four. The plane representation
has scalar commutant by direct multiplication. Within each triple
the three projections sum to \(I\) by the
[orthogonality calculation](four-strand-cube-abelian.md#the-twelve-independent-coordinates)
and unitarity at the root. The two moving projections are interchanged
by \(M_0\), so the block diagonal part of either is \((I-P_i)/2\).

Let dots denote \(y\,d/dy\). The block diagonal part of
\(\dot M M_0^{-1}\) for the base braid has values \(-1,-4\)
on plane and line from its eigenvalues \(-y^{-1},y^{-4}\).
Each cube adds three times its projection. The additional block
diagonal contribution for the rational coordinates is
\[
                    \frac98\sum_i(I-P_i)=\frac98(4I-2\Pi).
\]
Thus the resulting values are \(5/4,1/2\).
In the folded matrix the logarithmic derivative is scalar, because
the four folded projections sum to \(2I\). Finally
\[
              K=-\frac{\tau}{4}(M_0-\omega^2 I).
\]
To see this, write \(H=\dot M M_0^{-1}\). Differentiation gives
\(\tau K=H M_0+M_0 H-M_0\), so only the block diagonal part of
\(H\) contributes. Substitution gives the formula.

By tracelessness, (4) now gives \(\Delta B_3=-\Delta A_2/4\).
Thus the affine change of \(J\) vanishes at the rational coordinates
and is zero modulo \(c_0\) at the actual coordinates. This proves (6).

## Lifting when the conditions pass

Put \(t_i=h_i-f_i\) in this section. Use the
[commutator words](four-strand-cube-lifting.md#a-recurrence-with-unit-multiplier)
\(W_q(a),D_q=W_q(a)W_q(c)^{-1}\). Recall \(D_q\) folds to the
identity. The following entries are changes in the pair
\((A_q,B_{q+1})\).

| Multiplier | \(q\ge2\) even | \(q\ge3\) odd |
|---|---|---|
| \(cD_qc^{-1}\) | \((-1,1-d_2)\) | \((-1,1-d_2)\) |
| \(D_q\) | \((0,d_3-d_4)\) | \((2,1-d_1-d_2)\) |
| \(W_q(a)\) | \((0,t_3-t_4)\) | \((0,t_3+t_4-2t_2)\) |

It suffices to check \(q=2,3\) on the seven affine interpolation
points, which the certificate does using the original signed Laurent
matrices. Indeed the recurrence for the leading coefficient in
powers of \(P=yu\) multiplies it by \(\omega\) when the order
increases by two. In powers of \(u\) the multiplier is
\(\omega^2\omega=1\). This works in the folded block as well,
where the same adjacent relation holds. Equations (3),(4) now
give the whole table, independent of previous corrections in
\([N,N]\).

The first row proves sufficiency for precision three under (5),
by cancelling \(A_2\). For all higher precisions we use also
conjugates of the listed words by \(a,b\) and their products.
The braids \(a,b\) commute with the base \(b_*\).
Their action on \(f,h\) is the simultaneous even
permutation action in the [abelianization proof](four-strand-cube-abelian.md).
Thus all even permutations of indices in the table are available.
In detail, conjugate the starting word instead of the multiplier,
and use kernel conjugation to restore the representative (2)
up to a commutator factor. Kernel conjugation on the multiplier
leaves its leading matrices unchanged since the conjugator is
identity at the root.

For even \(q\) the last two rows therefore generate all pairs
\((0,d_i-d_j)\) and \((0,t_i-t_j)\). For odd \(q\), subtract
two second-row entries with one index in common to obtain the
\(d\) differences. In the last row fix the index of the coefficient
\(-2\) and vary the other pair cyclically to obtain the \(t\)
differences. The gcd of the two sets is exactly \(c_0\) because
\(f=t-d,\ h=2t-d\).

When \(c_0=1\), this gives \((0,1)\). Together with the first
row it spans \(\mathbb Z^2\). When \(c_d=1\) the first two
rows alone suffice, preserving the fold. Starting with \(B_2=0\),
set \(A_q,B_{q+1}\) to zero together for \(q=2,3,\ldots,m-1\).
Each step preserves \(B_q\) by (3) and all lower coefficients.
Finally use the [permutation adjustment](four-strand-cube-lifting.md#choosing-the-permutation-last)
in \(\gamma_m N\cap\ker p\) to obtain a knot closure. Undo the
initial conjugation if needed, which restores the original fold
when the corrections all fold to the identity.

The same construction can deliberately leave \(A_m\ne0\) at
the next step and adjust the permutation at depth \(m+1\).
Consequently the unlimited finite precision in the theorem can
be attained by knots with **nonconstant** Jones polynomial.

Run the exact checks with

```sh
python3 scripts/four-strand-cube-classes.py
python3 scripts/four-strand-cube-abelian.py
python3 scripts/four-strand-cube-lifting.py
python3 scripts/four-strand-cube-scalar.py
```
