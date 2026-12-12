# Positive consecutive end powers

Consider a four-braid
\[
                        g c^k h c^{k-1},\qquad k\ge5 ,
\]
where \(g,h\) are arbitrary three-braids on \(a,b\). Assume the writhe
\(w\) is \(1\) or \(-1\). These are the only surviving writhes
for two positive end powers \(k,k-1\) once \(k\ge6\), by the
[power quotient test](four-strand-power-quotient.md) at both orders.

Here are two exclusions (paper proofs). The Jones polynomial of
a knot in this class cannot be one if

* either lower left entry in the integral three-braid matrices vanishes, or
* both diagonal polynomials \(D_g,D_h\) have minimum degree at most
  \(-1\) and maximum degree at least three.

The argument gives a more general sign obstruction. The leading
coefficient of the product trace of two three-braids can be read in
two ways, from the Jones equation near infinity and from an integral
inequality at one.

## Two estimates at infinity

Use the [interpolation notation](four-strand-twist-splits.md#interpolation-and-the-two-derivatives)
\(y=-t,\ r=y+y^{-1},\ p=r-1,\ d=1-y,\ L=2-r\), and set
\[
 M=2k-1,\quad D=k(k-1),\quad e=w-M,\quad
 \Pi=(y^k-1)(y^{k-1}-1),\quad Y=y^k+y^{k-1}-r.
\]
Write \(\tau\) for the three-braid trace of \(gh\).
Assuming Jones one, we have
\[
             \Pi E/L=T-Y(\tau-r),\qquad T=d(-y)^{-(w+1)/2}.
\]
Remove outside powers of \(a\) to write the word as
\(g a^i c^k h a^j c^{k-1}\), reusing \(g,h\) for the shortened
pieces. Keep \(\tau\) and the total exponent \(e\) unchanged,
so that \(\tau\) now refers to \(g a^i h a^j\).
Use the [two trace identities](four-strand-opposite-powers.md#a-relation-independent-of-the-twist-size)
with \(Z_0\) as there, and set
\[
\begin{gathered}
 S=D_gD_h,\qquad N_0=y^{e+2}\bar S,\qquad
 J=(rd-D_g)(rd-D_h),\\
 F=(D_g-d)(D_h-d),\qquad G=y^{e+2}\bar F,\\
 d^2\tau=N_0+S-pZ_0,\qquad
 pN_0-J=pt E,\qquad p^2Z_0-r F=pt(E-L(\tau-r)).
\end{gathered}
\]
A bar inverts \(y\). Since \(y^{e+2}\bar Z_0=Z_0\), taking
\(y^{e+2}\) times the reciprocal of the last equation and
subtracting the original gives
\[
 F-G=\frac{p d^2}{\Pi}\left((y^M-1)\tau-y^M+y^e+r(1-y^w)\right).
\]
Here \(\tau=y^e\bar\tau,\ \bar T=-y^w T\), and
\((1+y^{2w})T/r=y^w-1\) for either writhe.

Write \(\deg\) for the highest degree, with \(\deg 0=-\infty\),
and put \(b=\max(4,\deg(p d^2\tau))\). Each of the following
three differences has degree at most \(b-(k-1)\):
\[
 \boxed{\quad pN_0-J,\qquad F-G-p d^2(\tau-1),\qquad
                   p^2 Z_0-pF-G-p^2 d^2 .\quad}                       \tag{1}
\]
For the first use \(tL=d^2\) and \(\deg\Pi=M\). For the second,
after extracting \(pd^2/\Pi\), the numerator is
\((y^k+y^{k-1}-2)\tau+1-y^k-y^{k-1}+y^e+r(1-y^w)\).
The last difference is the sum of the first two.

## Integral test

Use the integers \(A,B,R=\tau(1)-2\) from the
[derivative calculation](four-strand-twist-splits.md#interpolation-and-the-two-derivatives),
with the outside powers **included**. Since \(M^2=4D+1\)
and \(\epsilon=w\), there is an integer \(z\) such that
\[
       A=4w+Mz,\qquad R=wM+Dz,\qquad B=-4-wM-(D+1)z .                 \tag{2}
\]
Indeed \(MR-DA=w\) first gives \(A\equiv4w\bmod M\), and
\(Me-(D+1)R-DB=-1\) gives the last identity.
In particular \(A\ne0,\ |R|\ge M\), and \(A,R\) have the same sign.
Here \(D\ge2M\).

The trace \(\tau\) has all nonzero coefficients of that sign.
Indeed \(|\tau(1)|>2\), so use the
[hyperbolic three-braid normal form](four-strand-unitary-obstruction.md#the-other-folded-images).
Up to conjugacy and center this is a positive shear word
in \(a,B_0=b^{-1}\), whose Burau matrices have nonnegative
Laurent coefficients in \(y\). A central generator \(Z=(ab)^3\)
acts by \(-y^3\).

## A zero entry

Let the first lower left entry vanish at one. Then the first piece
is \(g=Z^j\) after moving all outside powers into the second piece,
by the projective quotient. Here \(j\) denotes the central exponent.
By \(A\ne0\), the second entry \(-\mu\) is nonzero and \(j\) odd.
Thus \(A=-4\mu,\ B=R+8+6j\mu\). Substituting into (2) gives
\[
             (M(M-3j)+1)\mu=6M-w .
\]
If \(M\ne3j\), their difference is even, giving \(|\mu|\le3\).
Reduction modulo \(M\) then forces \(\mu=-w,\ 3j=M+6w\).
In either case \(c_0=3j\ge3\), and \(|\mu|\) is odd.

Now \(D_g=-y^{c_0}d,\ Z_0=0\). Put \(H=\deg J,\ P=\deg(pN_0)\).
We have \(H=c_0+1+\deg(rd-D_h)\ge5\).
For this and subsequent degree comparisons use the
[representatives and endpoint rules](four-strand-opposite-powers.md#representatives-and-the-zero-case).
In particular \(\deg(rd-D_h)\ge1\) and
\(\deg D_h\le1+\deg(rd-D_h)\).
Thus \(b\le\max(H+2,P)\) by the trace identity.
By (1), \(P=H\). Also
\[
                 G=(1+y^{-c_0})(N_0+y^e d^2)
\]
has degree \(H-1\). The error bound in (1) is at most \(H-2\).
If \(H=5\), then \(c_0=3\) and \(\deg(rd-D_h)=1\), so
\(\deg D_h=2\) and \(\deg(pF)=7\), impossible in (1).
Otherwise the third comparison requires \(\deg(pF)=H-1\)
with leading coefficient opposite to that of \(G\).
Equivalently
\[
               \deg(rd-D_h)=2+\deg(D_h-d).
\]
This requires \(\deg D_h=1\) with leading coefficient \(-1\),
and the next coefficient of \(D_h\) must vanish since \(J\)
has leading coefficient of absolute value one. A unit entry
does not have this endpoint. For a nonunit piece,
[the coefficient formula (8)](four-strand-exchange-detection.md#representatives-and-the-two-ends-of-the-polynomial)
forces \(B_0 a^v B_0\) before the center. The negative central sign
and upper degree one imply \(v\equiv4\bmod6\).
Hence \(|\mu|=v+2\) is even, a contradiction.


## A forced sign for the leading coefficient

Take both lower left entries nonzero. Use the same
[representatives](four-strand-opposite-powers.md#representatives-and-the-zero-case)
as above. For each piece let \([l,u]\) be its interval and
\(\eta\) its central sign, so the representative has writhe \(l+u\).
At one let its diagonal entries be \(\eta q\alpha,\eta q\gamma\),
and the lower left entry \(\eta q\) with \(q>0\).
For \(q\ge2\) both diagonal ratios are at least \(1/q\).
They are both one for \(Z^l B_0\) in the unit convention (with
\(l\) here the central exponent), both zero for a starred unit.
Write \(\sum\) for the sum over the two pieces. Put
\[
  \delta=\eta_g\eta_h,\quad Q=q_g q_h,\quad
  \Delta=\sum\eta/q,\quad
  x=\frac{A}{\delta Q}=-i-j-\sum(\alpha+\gamma)+2\Delta .
\]
Multiplying the two integral matrices and using determinant one gives
\[
 \frac{R}{\delta Q}
  =(\alpha_g+\gamma_h+j)(\gamma_g+\alpha_h+i)-\Delta^2
  \le x^2/4-x\Delta .                                                  \tag{3}
\]
The two factors sum to \(2\Delta-x\).

Set \(H=\deg J,\ P=\deg(pN_0)\), and for each piece use
\[
             s=\deg(rd-D_g)-u,\qquad \chi=\deg_-D_g-l
\]
with \(\deg_-\) the lowest degree. Here \(s\ge-1\), and \(\chi\)
is one for a starred unit and zero otherwise. We claim
\[
          P\ge H\quad\Longrightarrow\quad
                    \operatorname{sign}(\text{leading term of }\tau)=-\delta .
                                                                         \tag{4}
\]
Indeed \(P-H=i+j+3-\sum(s+\chi)\), and
\(s+\chi+\alpha+\gamma+2\eta/q\ge-2\) on each piece.
Consequently \(x/4-\Delta\le7/4\). But if \(x>0\), (2) and
(3) would give
\[
                  2\le(D-1)/M\le R/A\le x/4-\Delta .
\]
Thus \(x<0\), proving (4) by the sign property of the trace.

We always have \(b\le\max(4,\deg F,\deg G)\) by the second
difference in (1). In particular, if
\[
                       \sum(\deg_-D_g-\deg_-(D_g-d))\le k-1 ,
\]
then \(\deg G\le P+k-2\). Since \(\deg F\le H+2,\ H\ge2\),
the error bound in (1) is strictly below \(\max(H,P)\).
Hence \(P=H\), including equality of leading coefficients.

To finish the claimed second exclusion, suppose both diagonal
polynomials reach at least three at the top and at most \(-1\)
at the bottom. Now \(P=H,\ \deg G=H-1,\ \deg F=H\ge6\),
and \(F\) has leading coefficient \(\delta\). By (1),
\(pd^2\tau\) has the same leading term. This contradicts (4).
