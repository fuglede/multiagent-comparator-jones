# Two occurrences of the last generator with equal signs

The [two-crossing theorem](four-strand-two-crossings.md) now gives
detection in full for both sign choices. The trace identities and
coefficient formulas used for the equal signs are derived here.

The [exchange theorem](four-strand-exchange-detection.md) deals with
opposite signs. Here is a different obstruction for equal signs.
Use \(a,b,c\) in order, and mirror the whole word if necessary to
make the two occurrences of \(c\) positive.

**Theorem (paper proof).** Suppose \(g c h c\) closes to a knot,
with \(g,h\in\langle a,b\rangle\). Use the three-braid Burau matrices
of the [exchange calculation](four-strand-exchange.md) and put
\[
          D_g=(M_g)_{21}+(1-y)(M_g)_{22}.
\]
If **both** \(D_g,D_h\) have minimum degree at most \(-2\) and maximum
degree at least \(4\), then the knot has Jones polynomial different
from one. There is no restriction on the coefficients in between.

For example, the theorem applies to pieces of the form
\(a^i b^{-i_0}a^{v_1}b^{-i_1}\cdots a^{v_k}b^{-i_k}a^j\)
with arbitrary outside powers, positive internal run lengths, and
\(\sum v_i\ge4\). It also allows central twists. The two degree tests
below the theorem are read after the sign choice for \(c\).

The [alternating representative argument](four-strand-equal-sign-alternating.md)
also handles short positive runs when both central powers vanish.
It classifies the possible unit-Jones knots in that case.
The [reflection and determinant argument](four-strand-equal-sign-interior.md)
gives detection with arbitrary central powers whenever both degree
intervals contain 2 strictly, including endpoints at 1 or 3.
The [unit-entry result](four-strand-equal-sign-unit-entry.md)
covers a monomial on either side, with the other piece unrestricted.
The [exterior interval proof](four-strand-equal-sign-exterior.md)
handles one interval missing 2 and one containing it strictly
when the product of the corrected polynomials has span at least 18.
The [endpoint proof](four-strand-equal-sign-endpoints.md) completes
detection for that span range without restrictions on the intervals.

The key is to eliminate a three-braid trace by reciprocity. This
determines the relative displacement of the pieces up to two choices.
A comparison of four coefficients then gives the contradiction.

## Removing the trace

Retain \(t=-y,\ d=1-y,\ r=y+y^{-1},\ p=r-1,\ J_g=rd-D_g\)
and use a bar for inversion of \(y\). Write \(w\) for the total
writhe, \(e=w-2,\ j=-(w+1)/2\), and set
\[
   S=D_gD_h,\qquad \tau=\operatorname{tr}(M_gM_h),\qquad
   N=y^{e+2}\bar S.
\]
Assume unit Jones. The [writhe argument](four-strand-unitary-obstruction.md)
gives \(w\in\{-5,-3,-1,1,3,5\}\). We have
\[
       pN-J_gJ_h+p(y-y^{-1})(\tau-r)=p d\,t^j .                        \tag{1}
\]
Indeed the positive crossing after removing its vertical factor
satisfies \(c=(1+y)I-y c^{-1}\) in the bracket algebra.
Apply this at the last crossing. In the four-strand trace with loop
factor restored, the identity term is a positive stabilization with
trace \(d(\tau-r)/t\), since a positive stabilization multiplies
the normalized closure trace before writhe correction by \(-A^2\).
The inverse term gives the exchange trace \((N-J_gJ_h/p)/t\)
by the [partial closure formula](four-strand-exchange.md#a-reciprocal-equation).
The target trace is \(d t^j\), giving (1).

The diagonal reciprocity in the exchange calculation gives
\(\tau=y^e\bar\tau\), by adding the two diagonal entries in the
orthogonal basis. Add \(y^e\) times the reciprocal of (1) to (1).
The \(\tau\) terms disappear. Completing a product, put
\[
 G_g=D_g+y^2,\quad G_h=D_h+y^2,\qquad
 \Xi=G_gG_h-y^{w+1}\overline{G_gG_h}.
\]
The resulting equation is
\[
 \Xi=y^2\left[y^2-y^{e-3}+rd(1+y^{e-2})
       +p\left(\frac{t^j-y^{e-1}t^{-j}}r-(1+y^{-1})(1-y^e)\right)\right]. \tag{2}
\]
For example, the two coefficients of \(\bar S,S\) on the left before
dividing by \(dr\) are \(y^e(py^2-1)\) and \(py^{-2}-1\).
Here \(py^2-1=-ydr\) and \(py^{-2}-1=dr/y^2\).
For \(w=-1,1,3\) the right side is zero. For \(w=-5,-3\) its
top degrees are \(4,3\), respectively. For \(w=5\) it has top term
\(y^7\). These follow by substitution into (2).

## Relative powers and the second equation

An absolute lower left entry one at \(y=1\) gives a monomial \(D\)
by the [unit-entry calculation](four-strand-exchange.md#when-one-absolute-value-is-one).
The entries are odd since replacing the last crossing by its inverse
preserves the permutation. We may therefore use the alternating
representatives and the [coefficient calculation](four-strand-exchange-detection.md#representatives-and-the-two-ends-of-the-polynomial)
for both pieces. Write \(g_0,h_0\) for the representatives without the
outside powers of \(a\). Use \(l_g,u_g\) for the two extremes of \(D_g\),
\(\epsilon_g\) for their common coefficient, and \(e_g=l_g+u_g\)
for the writhe of \(g_0\). Use analogous notation for \(h\).
By cyclic permutation and commuting \(a\) through \(c\), the word is
\[
          g_0 a^i c h_0 a^k c,\qquad i+k=e-e_g-e_h.
\]
These outside powers leave \(D_g,D_h\) fixed.

Let \(U=u_g+u_h,\ L=l_g+l_h\). The degrees of \(G_gG_h\) run
from \(L\) to \(U\), since \(l_g,l_h\le-2\) and \(u_g,u_h\ge4\).
The highest degree \(U\ge8\) exceeds every top degree in (2), so
\[
                     U+L=w+1,\qquad i+k=-3.                            \tag{3}
\]

Put \(c_g=(M_{g_0})_{21}\), \(c_h=(M_{h_0})_{21}\) and
\[
         Z=y^{i+e_h+1}c_g\bar c_h+y^{k+e_g+1}\bar c_g c_h .
\]
In the orthogonal basis \((1,0)^t,(1,d)^t\) the matrix for \(g_0\) is
\[
          \frac1d\begin{pmatrix}
          R_g&-p y^{e_g+1}\bar c_g\\ c_g&D_g
          \end{pmatrix},
          \qquad R_g=-y^{e_g+1}\bar D_g .
\]
Indeed the invariant form in this basis is diagonal with entries
\(1,-p\). Taking the determinant also gives
\[
                          D_g\bar D_g=1-p+p c_g\bar c_g .               \tag{4}
\]
Since \(a\) acts by \(\operatorname{diag}(y,1)\), multiplication gives
\(d^2\tau=N+S-pZ\). Substitute into (1) and multiply by \(yd\) to get
\[
 \begin{split}
 p^2(1+y)Z
   &= r\left[p y^{e+3}\bar S + S -y d^2(D_g+D_h)\right]+K,\\
 K &= y p d^2 t^j + y r^2 d^3 - p(1+y) r d^2 .
 \end{split}                                                          \tag{5}
\]
The degree of \(K\) is at most six.

The extremes of \(c_g\) are \(l_g+1,u_g\), both with coefficient
\(\epsilon_g\). The high end follows from the positive factors of
the alternating word, and the low end follows by reversal as detailed
below. Thus the highest degrees of the two terms in \(Z\) are \(U+i\)
and \(U+k\). They differ by (3). The highest degree on the right of
(5) is \(U+2\), attained only by the first term in the bracket.
Consequently \(\max(i,k)=-1\). Swap the pieces if necessary and take
\(i=-1,\ k=-2\).

## The four coefficients

Work modulo \(x^4\) at \(x=1/y=0\). Record the high and low ends by
\[
  H_g=\epsilon_g x^{u_g}D_g(1/x),\quad E_g=\epsilon_g x^{-l_g}D_g(x),
  \quad C_g=\epsilon_g x^{u_g}c_g(1/x),\quad
  T_g=\epsilon_g x^{-l_g-1}c_g(x).
\]
Each has constant coefficient one. To verify the assertion for \(T_g\),
the transposition calculation in (10) of the exchange proof gives
\(T_g=C_{g^{\rm rev}}\), where reversal reads the alternating runs
backwards. Also \(H_g=H_{g^{\rm rev}}\). We will use the following
simple consequence of the same matrix calculation.
If the final negative run has length \(b\) and there is a positive
run, then
\[
                  C_g/H_g=1+x^b(1+O(x)).
                                                                         \tag{6}
\]
Indeed \(H_g=C_g+(1-1/x)P_{22}\) with \(P_{22}=x^{b+1}(1+O(x))\)
in the normalized matrix of that calculation. For a single negative
run replace \(b\) in (6) by \(b-1\), since \(P_{22}=x^b\). In this
case \(b=u_g-l_g\ge6\).

Set
\[
  P=1-x+x^2,\qquad R=1+x^2,\qquad
  A=\frac{C_g T_h}{H_g H_h},\qquad B=\frac{E_g E_h}{H_g H_h},
  \qquad
  \xi=\frac{\epsilon_g x^{u_g-2}}{H_g}+
      \frac{\epsilon_h x^{u_h-2}}{H_h}.
\]
Thus \(\xi=O(x^2)\). The coefficient of the possible writhe-five
exception will be denoted by
\[
           \rho=\epsilon_g\epsilon_h [w=5,\ U=10].
\]
The following congruences use only units in \(\mathbb Z[[x]]\) as
denominators.

1. From (2) and (3),
   \[
                         B\equiv 1+\xi-\rho x^3 .
   \]
   In fact divide (2) by \(\epsilon_g\epsilon_h y^U H_g H_h\).
   The product of the two high-end corrections has order at least
   four, and each low-end correction starts at \(2-l\ge4\).
   For \(w=5\), (3) and \(L\le-4\) give \(U\ge10\), explaining
   the sole possible cubic contribution on the right.
2. From (4), \(H_g E_g\equiv P C_g T_g\), since \(1-p\) contributes
   first at order \(u_g-l_g-1\ge5\). In particular
   \(T_g C_h/(H_g H_h)\equiv B/(P^2 A)\).
3. Divide (5) by \(\epsilon_g\epsilon_h y^{U+2}H_g H_h\). Using
   \(i=-1,\ k=-2\), the result is
   \[
       (1+x)(P^2 A+x B/A)
             \equiv R\big(P B+x-(1-x)^2\xi\big).                        \tag{7}
   \]
   The term from \(K\) has order at least four.

Insert the first congruence into (7). The coefficient of \(\xi\)
after subtraction is \(x(1+x)/A-RP+R(1-x)^2=O(x^2)\).
The contribution at \(A=B=1,\ \xi=0\) is
\((1+x)(P^2+x)-R^2=x^3(1-x)^2\). Thus
\[
          (1+x)(P^2-x/A)(A-1)+(1+\rho)x^3\equiv0\pmod{x^4}.            \tag{8}
\]
The first factor multiplying \(A-1\) is a unit with constant one.
So \(A\equiv1\pmod{x^3}\). By (6), \(A\) is the product of two
series whose first nonconstant terms have positive coefficient,
coming from the last run of \(g_0\) and the first run of \(h_0\).
Neither run can have length one or two. In particular the cubic
coefficient of \(A\) is nonnegative. Equation (8) requires
\(\rho=-1\).

This would force \(w=5,\ U=10,\ l_g=l_h=-2\) by (3). For either
piece \(4\le u\le6\). In the alternating representative with center
\(m\), total positive length \(A_0\) and total negative length \(B_0\),
we have \(3m-B_0=-2,\ 3m+A_0=u\). One end run has length at least
three, so \(1\le m\le2\). The choice \(m=2\) would give \(A_0=0\)
and \(B_0=8\), contradicting oddness of the lower left entry.
Thus both central exponents are one, making
\(\epsilon_g\epsilon_h=1\). This contradicts \(\rho=-1\) and
proves the theorem.

Equations (1), (2) and (5) still hold when one of the degree
inequalities fails, with the original definition of \(i,k\) before (3).
