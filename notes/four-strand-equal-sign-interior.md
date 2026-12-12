# Equal-sign detection when both degree intervals contain 2 in their interiors

**Theorem (paper proof with a short exact certificate).** Use \(a,b,c\)
for the positive generators, \(B=b^{-1}\), \(Z=(ab)^3\), \(y=-t\).
Consider \(g c h c\) with \(g,h\) arbitrary three-braids. Let
\[
             D_g=(M_g)_{21}+(1-y)(M_g)_{22}
\]
in the [three-braid matrices](four-strand-exchange.md#a-reciprocal-equation).
Suppose each of \(D_g,D_h\) has at least one exponent **strictly below
2** and one **strictly above 2**. A knot closure with Jones polynomial
one is unknotted.

This removes the margins in the earlier
[equal-sign obstruction](four-strand-equal-sign.md). Central powers
of both signs are allowed. The endpoints 1 and 3 need special care.
In fact there are unbounded families at the boundary that reduce by
conjugation to braids of length at most eleven.

The proof uses a reflection of the two integer equations. In one of
the two descriptions a determinant inequality bounds the sum of
four ratios of matrix entries. A trace derivative then forces one
piece to be a pure power after removing its center and outside powers.
A second use of the same two equations leaves a few explicit families.

## Conventions and reflection

We use (1)–(8) of the [equal-sign note](four-strand-equal-sign.md)
and extend (9)–(10) of the
[alternating calculation](four-strand-equal-sign-alternating.md#two-equations-at-the-integral-point).
After moving outside powers, write the braid
\[
                          g a^i c h a^k c,
             \qquad g=Z^m W,\qquad h=Z^{m'}W'.
\]
Here \(W,W'\) are the [alternating representatives](four-strand-exchange-detection.md#representatives-and-the-two-ends-of-the-polynomial),
beginning and ending with \(B\). The lower left entries at one are
odd by the permutation test and cannot have absolute value one, since
that gives monomial \(D\). Use
\[
 M_g(1)=\epsilon\begin{pmatrix}a&b\\q&d\end{pmatrix},\qquad
 M_h(1)=s\begin{pmatrix}A&B\\Q&D\end{pmatrix},\qquad
 \epsilon=(-1)^m,\quad s=(-1)^{m'} .
\]
Inside matrix calculations the letters denote entries. In particular
\(q,Q\ge3\), \(1\le a,d<q,\ 1\le A,D<Q\). Write \(V,J\) for the
numbers of \(a,B\) in \(W\), \(N=V+J\), \(l=3m-J,\ u=3m+V\).
These are the extremes of \(D_g\), the representative writhe is
\(e_g=l+u\), and \(q\ge N\). Use subscripts on the extremes when
needed and let \(M\) be the length of \(W'\).

Let \(w=e_g+e_h+i+k+2\) be the writhe and put
\[
 x=\frac aq+\frac DQ,\quad z=\frac dq+\frac AQ,\quad
 S=\frac\epsilon q+\frac sQ,\quad
 \sigma=(-1)^{(w+1)/2},\qquad
 \delta=\begin{cases}-8&w=-3,\\8&w=5,\\0&\text{otherwise}.\end{cases}
\]
For \(g\) set \(\tau_g=a+d,\ f_g=e_g-4\), and
\(\psi_g=(q-\tau_g-\epsilon f_g)/(q+\epsilon)\). Likewise for \(h\).
The same determinant and derivative calculations as in (9)–(10),
keeping the signs of both lower left entries, give
\[
\begin{split}
 (1+2x+2k)(1+2z+2i)&=(1+2S)^2-\frac{2\sigma\epsilon s}{qQ}, \tag{11}\\
 \psi_g+\psi_h &= i+k+3+\frac{\delta\epsilon s}{(q+\epsilon)(Q+s)} .
                                                                    \tag{12}
\end{split}
\]

We use these equations in either of two sets of coordinates. Reflect
both pieces by \(g^\dagger=aZ\,\operatorname{mirror}(g)\,a\), and set
\[
       i^\dagger=-3-i,\quad k^\dagger=-3-k,\quad
       w^\dagger=14-w,\quad \delta^\dagger=-\delta .
\]
The transformation is involutive. The new writhe is a parameter in
the transformed formulas. We make **no assumption of unit Jones for
the transformed braid**. We use the [writhe bound](four-strand-unitary-obstruction.md)
only on the original braid. Thus in either description
\(-5\le w\le19\), and a value above five specifies a reflected row.

Here are checks on the transformation.

* We have \(D_{g^\dagger}=y^4\bar D_g,\ c_{g^\dagger}=y^5\bar c_g\)
  for \(c_g=(M_g)_{21}\), since mirroring sends both to \(-y\)
  times the reciprocal. The two outside powers preserve \(D\),
  and the right power of \(a\) multiplies \(c\) by \(y\).
  The extra factor cancels between \(c\) and \(\bar c\) in (5).
  Thus \(l^\dagger=4-u,\ u^\dagger=4-l,\ e_g^\dagger=8-e_g\).
  The sign is unchanged and the two unsigned diagonal entries become
  \(q-a,q-d\). They are already in the required residue ranges, so no
  further outside powers are needed. Indeed these two residues determine
  the two outside shears uniquely once the lower left entry and the
  projective representative are chosen.
* Under reflection \(x,z\) become \(2-x,2-z\), each \(\psi\) changes
  sign, and \(\sigma\) is unchanged. This proves (11) and (12) in
  the new coordinates. In (2), \(G_g\) becomes \(y^4\bar G_g\), so
  the right hand side becomes \(y^8\bar\Xi\). In (5), the sum called
  \(Z\) there becomes \(y^7\) times its reciprocal. Multiplying the
  reciprocal equation by \(y^8\) gives the same formula with
  \(K^\dagger=y^8\bar K\). Its top degree is at most eleven.
* As usual one may exchange the pieces and powers cyclically, or read
  the word backwards and cycle, reversing both pieces and interchanging
  \(i,k\). Reversal preserves the closure and commutes with reflection.

## Leading terms

We first assume \(N+M>10\). The short inputs are handled below.
Write \(U=u_g+u_h,\ L=l_g+l_h\). In (2) the extremes of \(G_gG_h\)
are \(U,L\), since both intervals contain 2 strictly. The original
right hand side has top degree at most four, except for seven at
\(w=5\). In that exception \(U-(w+1-L)=U+L-w-1\) need not initially
be known, but \(U+(w+1-L)=N+M+6>16\). Hence the larger high term
exceeds seven. For all other writhes \(U\ge6\) suffices. So
\[
                        U+L=w+1,\qquad i+k=-3.
\]
Moreover \(U\) exceeds the top degree of the right side by at least
two. This gap is unchanged by reflection, since both sides are
reciprocal up to the factor \(y^{w+1}\) and sign.

The top degree on the right of (5) is \(U+2\), from the first term.
The \(K\) term misses the first two coefficients in either description.
In the original this follows from \(U\ge6,\ \deg K\le6\), and in
the reflected description from \(2U=N+M+w+1\ge22,\ \deg K\le11\).
The two terms on the left have degrees \(U+3+i,U+3+k\). Thus
\(\{i,k\}=\{-1,-2\}\). Orient by reversal as needed to take
\(i=-1,\ k=-2\).

Let \(I_g,J_g\) denote first and last run lengths of \(B\), taking
both to be \(q\) for \(W=B^q\). We need the next term at both ends.
With brackets denoting truth values, it gives
\[
\begin{split}
 [J_g=1]+[I_h=1]&=-\epsilon[l_g=1]-s[l_h=1],\\
 2-[I_g=1]-[J_h=1]&=-\epsilon[u_g=3]-s[u_h=3].                         \tag{13}
\end{split}
\]
For clarity, use the [four series \(C,T,H,E\)](four-strand-equal-sign.md#the-four-coefficients)
of the earlier calculation, with series variable \(X=1/y\).
Put \(\mathcal A=C_g T_h/(H_g H_h)\),
\(\mathcal B=E_g E_h/(H_g H_h)\), and let
\(\alpha=\epsilon[u_g=3]+s[u_h=3]\),
\(\beta=\epsilon[l_g=1]+s[l_h=1]\).
The linear term of (2) gives
\(\mathcal B=1+(\alpha-\beta)X+O(X^2)\).
In (7), the term denoted by \(\xi\) is \(\alpha X+O(X^2)\).
The linear terms give \([X]\mathcal A=-\beta\), the first equality
of (13) by (6). Reflect and interchange the pieces. Reflection swaps
\(C,T\) and \(H,E\), so the corresponding ratio after interchange
is \(T_h C_g/(E_h E_g)\). Its linear coefficient is
\(2-[I_g=1]-[J_h=1]\) by (8) and (10) of the
[exchange detection proof](four-strand-exchange-detection.md).
This proves the second equality.

## One of the pieces must be a power after removing the center

Suppose first neither piece is \(Z B^q\) (using its own \(q\)) in
either description. Then \(q,Q\ge5\). Indeed at absolute entry three
the only representatives are \(B^3,BaB\) with center exponent one
in our degree range. Reflection interchanges them.

Equation (11) reads
\[
           (3-2x)(1-2z)=(1+2S)^2-\frac{2\sigma\epsilon s}{qQ}.
\]
We have \(q+Q\ge N+M\ge12\). Thus \(1+2S\ge11/35\) and
the right side is at least \(51/1225>0\). Reflecting and interchanging
the pieces changes the two factors to their negatives in reverse order.
Choose the coordinates making both positive. In particular \(z<1/2\),
so \(J_g,I_h\ge2\) by the positive shear matrices. The arithmetic
mean bound gives
\[
                         x+z\le1-2S+3/(qQ).                           \tag{14}
\]
Indeed \(2-x-z\) is at least the square root of the right side of
(11). The difference from \(1+2S\) has absolute value at most
\(2/((1+2S+\sqrt{51/1225})qQ)<4/(qQ)\). Use integrality in
units of \(1/(qQ)\).

Assume both \(W,W'\) contain a positive letter. For the first piece put
\[
 R_g=(q+\epsilon)\left(\psi_g-1+2\tau_g/q+4\epsilon/q\right)
     =\tau_g-\epsilon f_g+3\epsilon+(2\epsilon\tau_g+4)/q .
\]
Then \(R_g\ge4/5\), and \(R_g\ge3\) except possibly when \(V=1\)
and \(\epsilon=-1\). To check this, expanding the integral shear
product gives \(\tau_g\ge2+VJ=N+1+(V-1)(J-1)\) from zero or one
positive off-diagonal term. Also \(|f_g|\le N-2\). Hence for
\(\epsilon=1\) we have \(R_g\ge6\). For \(\epsilon=-1\),
\[
 R_g\ge (V-1)(J-1)+2(u-3)-2(\tau_g-2)/q .
\]
The end runs give \(\tau_g/q\le1/I_g+1/J_g\le3/2\) and \(J\ge3\).
If \(V\ge2\), either \(u\ge V+3\ge5\) or \(V\ge6\) since \(m\) is
odd. These yield the stated bound. For \(V=1\), \(u\ge4\),
\(\tau_g=J+2,\ q=J+I_g J_g\ge2J-1\), giving at least \(4/5\).
The same estimates apply to the second piece with the ends reversed.

By (12) and (14),
\[
      \frac{R_g}{q+\epsilon}+\frac{R_h}{Q+s}
       \le \frac{6}{qQ}+\frac{8}{(q+\epsilon)(Q+s)} .
\]
If one \(R\) is at least three, clearing denominators contradicts
this inequality. For example
\(3(Q-1)+(4/5)(q-1)\ge76/5>14\) is a lower bound on the left after
multiplication by \((q+\epsilon)(Q+s)\). When a sign is positive
use \(R\ge6\) for that piece and
\(6(1+1/5)^2+8<17\) on the right, with left side at least \(6\cdot4\).
If both are exceptional, (13) gives \(I_g=J_h=1\) as both maxima
exceed three. Then \(q=2J-1,\ \tau_g=J+2\), and similarly for \(h\).
This gives \(x+z=1+(5/2)(1/q+1/Q)\), contradicting (14).
So at least one piece is a pure power after removing its center.

## The power has center exponent one in some description

Continue under the assumption that neither piece is of the form
\(Z B^q\) in either description. By reversing and interchanging
together if necessary, take \(W=B^q\), keeping \(i=-1,k=-2\)
and \(x,z\) fixed. Since \(u_g=3m\ge3\), we have \(m\ge2\).
The second line of (13) forces \(u_h=3,\ s=-1,\ J_h=1\).
Thus \(W'\) contains both letters. Write \(V,J\) **now for its**
positive and negative counts, and \(r=I_h\ge2\).
We have \(V\ge6\) since \(3m'+V=3\) with \(m'\) odd,
\(J\ge3,\ M=V+J\ge9\). In particular
\[
      Q\ge J+V(J-1)\ge2M-3,\qquad
      e_h=6-M,\qquad e_g=M+w-5 .
\]
Use the positive integers \(F=Q-D,\ H=A-B\) and let \(t=F-A\).
We have \(AF+1=HQ\) by the determinant.

If \(\epsilon=-1\), substitution in (11) and (12) gives
\[
     (q-2)(t+2)=2qH-\sigma,\qquad
     (6m-6)(Q-1)=(M-t-2)(q-1)+\delta .
\]
Here \(t+2\ge3,\ m\ge3,\ q=6m+5-w-M\le6m+1\), using
\(w\ge-5,\ M\ge9\). This would require
\((6m-6)(2M-4)\le(M-3)6m+8\), impossible for \(M\ge9\).

Suppose now \(\epsilon=1\), and put \(c_0=q+2-e_g=2(1-l_g)\).
We claim \(c_0\ge6\). If \(l_g=1\), (13) fails since \(l_h=3-M\).
If \(l_g=0\) then \(q=3m\) would be even. In case \(l_g=-1\),
the coefficient argument of the [earlier note](four-strand-equal-sign.md#the-four-coefficients)
has just two extra terms. Here \(u_g=3m\ge6,\ q=u_g+1\),
\(u_h=3,\ l_h\le-6\). Set \(\xi=-X/H_h\). The high-end correction
for \(g\) starts at order four or later. The low-end correction for
\(g\) starts at \(+X^3\), so
\(\mathcal B\equiv1+\xi-X^3\bmod X^4\).
Indeed \(U=q+2=M+w-1\) is at least nine and the \(\Xi\) and \(K\)
terms are outside the four coefficients. For reflected rows use
\(\deg\Xi\le w,\ \deg K\le11\) and \(U\ge w+8\ge17\) by (2) and
reflection.
Equation (7) holds with this \(\xi\).
By (13), \(\mathcal A=1+O(X^2)\). The coefficient multiplying
\(\xi\) in the expansion of (7) is
\(X(1+X)/\mathcal A-(1+X^2)(1-X+X^2)+(1+X^2)(1-X)^2
=X^2+O(X^3)\).
The contribution \(-X^3\) from this product cancels the \(+X^3\)
from the low-end correction. Thus (8) holds with \(\rho=0\), an
impossibility by (6). This proves \(c_0\ge6\).

Now (11)–(12) give
\[
   (q-2)t=2q(H-1)+4(Q-1)+\sigma,\qquad
   c_0(Q-1)=(M-t-2)(q+1)-\delta .                                     \tag{15}
\]
In particular \(2H-1\le t<M-2\). On eliminating \(t\), using
\(4H-\sigma>0,\ q+1=M+w-6+c_0\), we obtain
\[
   (c_0+4)(Q-1)\le(q+1)(M-2H)+8,
   \qquad 10(Q-1)\le (M+19)(M-2H)+8 .                                 \tag{16}
\]
The second inequality uses \(Q-1>M-2H\).

If \(W'\) has one positive run, it is \(B^{J-1}a^V B\).
Then \(H=1,\ t=J-V-2>0,\ Q-1=(V+1)(J-1)\). The second equation of
(15) similarly gives \(6(V+1)(J-1)\le2V(M+19)+8\).
As \(J\ge V+3\), this forces \(V^2-13V+2\le0\).
Since \(V\) is a positive multiple of six and \(J\) odd, the only
possibilities are \((6,9),(6,11),(12,15)\).
In each, the second equation of (15) yields
\(c_0((V+1)(J-1)-2V)\le2V(M+13)+8\), so \(q<50\).
The first equation forces \(q>90\).

If there is more than one positive run write
\(W'=B^r W_0 a^\ell B\). The interior word \(W_0\) starts at a
positive letter and ends at a negative letter. Its upper left entry
is \(H\), at least \((V-\ell)+(J-r-1)\) by the elementary shear
product. For example the first positive run followed by the first
negative run gives \(1+ij\ge i+j\) for lengths \(i,j\), and each
further positive-negative pair adds at least the sum of its lengths.
The other entries in its first row and first column lie strictly
between zero and \(H\). Thus \(rH<F<(r+1)H\) and
\((\ell+1)H<A<(\ell+2)H\). It follows that
\[
    r\ge\ell+2,\qquad r<\ell+2+M/H,\qquad
    M\le H+\ell+r+1<2\ell+3+H+M/H .
\]
Since \(2\le H<M/2\), \(H+M/H\le M/2+2\).
Hence \(M<4\ell+10\), giving
\((M-6)/4<V<(3M-6)/4\) by \(\ell\le V-1,\ \ell\le J-4\).

In the positive shear expansion of \(Q\), choosing two distinct
positive runs contributes in total at least \((V-1)(J-2)\).
Indeed the three nonempty intervening and outside negative lengths
have product at least \(J-2\), and the sum of pairwise products of
positive lengths is at least \(V-1\). Thus
\[
      Q-1\ge 2VJ-3V+1>3M(M-6)/8+1
\]
by minimizing the concave quadratic at the two interval endpoints.
This contradicts (16) for \(M\ge12\). For \(M=11\), the only smaller
possibility as \(J\ge5\), one has \(V=6,\ J=5,\ Q-1\ge43\),
again excluded by (16). This finishes the proof that in at least
one description some piece is \(Z B^q\).

## Solving the power case

Take the description with \(g=Z B^q\), cycling and reversing as
needed to keep \(i=-1,\ k=-2\). We no longer assume \(z<1/2\).
Here \(e_g=6-q,\ e_h=q+w-5,\ \psi_g=0,\ \epsilon=-1\).
Use \(F=Q-D>0,\ H=A-B>0\) as above, and now set
\(t=F-A-2s\). Equations (12) and (11) in that order give
\[
          t=s\left(q+w-11-\frac{\delta}{q-1}\right),\qquad
          (q-2)t=2qH+\sigma s .                                        \tag{17}
\]
For the latter use \(AF+1=HQ\) and expand
\((1-2/q+2F/Q)(1-2/q-2A/Q)\).
If \(\delta\ne0\) then \(q-1\mid8\). Otherwise
\(q\mid 2(w-11)+\sigma\), a nonzero integer of absolute value at
most 33. Furthermore \(A(A+t+2s)+1=HQ\).

For transparency the [certificate](../scripts/four-strand-equal-sign-interior.py)
checks (17) for the odd \(3\le q\le33\), keeping positive integral
\(H\) and residues \(A\bmod H\) solving the last congruence.
It gives exactly these fourteen rows. Within each line the values of
\(w,t\) are paired in order, and \(w>5\) records reflection.
\[
\begin{array}{c|c|c|c|c|c}
 q&w&s&t&H&A\bmod H\\\hline
 3&-3,1,3,5&-1&7,7,5,7&1&0\\
 5&3&-1&3&1&0\\
 7&1&-1&3&1&0\\
 3&9,13,15,17&1&5,5,7,5&1&0\\
 21,23&1,-1&1&11,11&5&1\\
 9&15&1&13&5&2,3
\end{array}
\]

When \(H=1\), the second piece before its central power is
\(B^{A+t+2s} a^{A-1} B\), as seen by multiplying at one. This
description includes \(A=1\). Its central exponent is fixed by
\(6m'=q+w-5+t+2s+2\). Integrality removes \(w=-3,5,9,13\).
For \(w=15,17\) the exponent is four. The four remaining original
rows have exponent one.

For \(H=5\), write \(A=5n+r\) for the indicated residue. If \(n=0\),
the three possible words for \(r=1,2,3\) are \(B^3,BaB,BaB^2\),
respectively. None has the required exponent sum modulo six.
For \(n\ge1\) the second pieces including their center are
\[
 \begin{array}{c|l}
 r&h\\\hline
 1& Z^4 B^{n+2} a B^4 a^{n-1} B\\
 2& Z^4 B^{n+3} a^2 B^2 a^{n-1} B\\
 3& Z^4 B^{n+3} a B a B a^{n-1} B .
 \end{array}
\]
These formulas can be checked by the first column
\((A,(A(A+t+2s)+1)/5)^t\) and the exponent sum.
The normalized alternating representative is unique by the continued
fraction construction.

### Six families disappear by interpolation

For all four \(H=5\) rows and the two \(H=1\) rows at \(w=15,17\),
compute the difference between the two sides of the
[four-strand trace constraint](four-strand-unitary-obstruction.md#the-two-blocks)
in the original coordinates. In reflected rows use
\(g^\dagger a^{-2} c h^\dagger a^{-1} c\) and original writhe \(14-w\).
In each family the variable \(n\) (use \(n=A\) for \(H=1\)) occurs
once with each sign in the exponents of two generators. Each generator
in both Burau blocks satisfies \((X-I)(X-y I)=0\), directly from the
changed row. Thus its \(n\)-th power is affine in \(Y=y^n\) over
\(\mathbb Q(y)\), and its inverse power is affine in \(Y^{-1}\).
The trace difference is of the form \(f_{-1}Y^{-1}+f_0+f_1Y\).

The certificate compares the full Laurent polynomials at \(n=1,2,3\).
Within each row all three agree and are nonzero. Their lowest terms,
in the order \((q,w,r)=(21,1,1),(23,-1,1),(9,15,2),(9,15,3)\)
and then \(w=17,15\) for \(H=1\), are
\[
                 -y^{-18},-y^{-20},-y^{-10},-y^{-10},-y^{-8},-y^{-8}.
\]
Since \(y,y^2,y^3\) are distinct in \(\mathbb Q(y)\), interpolation
forces a nonzero constant in \(Y\) for every row. This test covers
all parameter values.

### The remaining families shorten by conjugation

We are left with
\[
 g=Z B^q,\qquad h=Z B^{n+t-2} a^{n-1} B,\qquad
 (q,w,t)\in\{(3,1,7),(3,3,5),(5,3,3),(7,1,3)\},\qquad n\ge1 .
\]
Use \(B Z=a^2 b a^2\). Moving the center of \(h\) to its end and
cycling gives the word
\[
      a^{n+1} z_q B^{n+t-2},\qquad z_q=b c Z B^q a^{-1} c .
\]
The Artin relations give
\[
  z_q=c^{1-q} b c a^2 b a c
      = c^{1-q} b a^2 b\, (c b a),\qquad z_q b=a z_q .
\]
Indeed \(Z a^{-1}=b a^2 b a\), and \(bcB=c^{-1}bc\).
The factor \(b a^2 b=Z a^{-2}\) commutes with \(a\), and
\((c b a)b=a(c b a)\). Thus the entire parameter cancels and the
word becomes \(a^{3-t} z_q\). Cycling the last \(c\) in the first
formula across the outside \(a\) power gives
\[
                       c^{2-q} b c a^2 b a^{4-t}.
\]
Equivalently the conjugator from the original word to this one
is \(c a^{n+t-2} b c\), multiplying on the left and its inverse on
the right.
Each of these words has length at most eleven. The
[eleven-crossing detection theorem](../Proofs/FourStrandElevenDetection.lean)
applies.

## Short inputs and reproduction

For \(N+M\le10\) the same integer identities suffice without any
degree matching. For fixed \(N,V\), the center range is exactly
\(3\le 3m+V\le N+1\). Place the \(V\) positive letters strictly
between the two end letters of the alternating word and keep odd
\(q\). There are 464 ordered pairs including the centers. For each
of the six original writhes the sum \(i+k=w-2-e_g-e_h\) is fixed.
Test (12) and solve the quadratic (11) for \(i,k\) over the integers.
There are sixteen survivors. The certificate checks that every one
is already among the four shortening families at \(n=1,2\), up to
cycling and reversing. This proves the theorem also for short inputs.

All finite arithmetic, including interpolation, runs with
`python3 scripts/four-strand-equal-sign-interior.py`.
No upper bound on the outside powers or central exponents is imposed
in the theorem.
