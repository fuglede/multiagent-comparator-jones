# One long negative power and one positive crossing

Use \(a,b,c\) in order in the four-strand braid group, and let
\(g,h\) be arbitrary three-braids on \(a,b\). Consider
\[
                        g c^{-n} h c,\qquad n\ge7.
\]
Assume the closure is a knot with unit Jones polynomial.
The [power quotient test](four-strand-power-quotient.md) gives
\(w\in\{1,3,-1\}\) without changing the displayed signs.

## The change in the trace comparison

Use the notation of the [positive-power proof](four-strand-one-long-power.md#the-two-traces).
Equations (1)–(5) there are algebraic, so put \(k=-n\),
\(e=n+w-1\ge5\). In particular
\[
 \begin{aligned}
 G_gG_h&=y^{e+3}\overline{G_gG_h},\qquad G_g=D_g+y^2,\\
 p d V_0&=\frac{d}{y^2}S+\frac{D_g+D_h}y
              -p y^e(\bar D_g+\bar D_h)+y-p y^{e-2},\\
 d^2\tau&=S+N_0-pZ_0,\qquad S=D_gD_h,\qquad N_0=y^{e+2}\bar S .
 \end{aligned}                                                         \tag{1}
\]
The same proof excludes \(A=\epsilon\), by the primitive
\(n\)-th root test. Thus
\[
   R=A+\frac{A-\epsilon}{n-1},\qquad |A|\ge n-2,\quad |R|\ge n-1,
                  \qquad 1<R/A\le1+\frac1{n-2}.                       \tag{2}
\]
So \(\tau\) is again hyperbolic, with all nonzero coefficients
of the sign of \(A\). Now the leading comparison is shifted by one:
\[
    V_0-y^{-1}\tau=(1-y^{-1})\frac{y^{-n}\tau-\tau_*}{y^{-n}-1},
                \qquad \deg(V_0-y^{-1}\tau)\le\max(1,\deg\tau-n).
                                                                         \tag{3}
\]
Here \(\deg\tau\ge(e+2)/2\) by reciprocity and the two positive
letter counts in cyclic shear form. Thus to read the top coefficients
of \(d^2\tau\) we multiply the second equation of (1) by \(yd/p\).

As before, if either piece is a power \(b^j\), \(j\ne0,-1\),
up to outside powers of \(a\), we have the unknot.
For \(j=1\) destabilize,
and for \(|j|\ge2\) use \(c^{-n} b^j c=c^{1-n} b c^j b^{-1}\)
and the two large-power results in the
[guide](four-strand-run-guide.md).

## Both intervals contain two strictly

**Proposition (paper proof).** Suppose both diagonal polynomials
\(D_g,D_h\) have minimum degree less than two and maximum degree
greater than two. Then the knot is trivial.

A unit entry has monomial \(D\). A zero entry would have
\(D=(-y^3)^j d\) for some integer \(j\). Hence we can use
the normalized pieces of the positive-power proof with absolute
entries \(q,Q\ge2\), central signs \(\eta_g,\eta_h\), lengths
\(N,N'\), and degree intervals \([l_g,u_g],[l_h,u_h]\).
As there, put \(U=u_g+u_h,\ \delta=\eta_g\eta_h\), and use
\(I=i+1\ge J'=i'+1\) for the shifted outside exponents.
Recall that the two end powers can be interchanged in the
Jones equation by interpolation. We may thus order the slots
independently of the pieces when comparing traces.

The product in (1) gives \(I+J'=-1\). Retain
\(A_*=A/(\delta qQ),\ R_*=R/(\delta qQ)\), the two diagonal
ratios \(\alpha_g,\gamma_g\) and
\[
  \theta_g=\alpha_g+\gamma_g-2\eta_g/q,\qquad
  \psi_g=\frac{q-T_g-\eta_g(l_g+u_g-4)}{q+\eta_g}
\]
using \(T_g\) for the unsigned trace of the normalized piece
at one, and similarly on \(h\). Equations (12)–(13) of the
positive-power proof give
\[
          \psi_g+\psi_h=0,\qquad A_*=3-\theta_g-\theta_h<0.           \tag{4}
\]
Indeed \(A_*>0\) would give \(R/A\le3/4\) by the same
arithmetic mean estimate. Thus both \(\theta\)'s exceed one.

In \(p d V_0\) the top possible degree is \(U-1\), with
coefficient divided by \(-\delta\) equal to
\[
                  1+\eta_g[l_g=1]+\eta_h[l_h=1].
\]
This follows from \(e=U+l_g+l_h-3\).
A positive value contradicts the leading sign by (3) and (4).
A negative value gives \(d^2\tau\) leading at \(U\) with
coefficient \(-\delta\), so \(pZ_0\) would lead there with
coefficient \(2\delta\). This requires \(I=J'\), impossible.
Consequently we can arrange
\[
           l_h=1,\quad \eta_h=-1,\quad l_g\le0,\quad
                       I=0,\quad J'=-1 .                              \tag{5}
\]
Indeed \(d^2\tau\) now has degree at most \(U-1\), so \(pZ_0\)
must start with \(S\) at \(U\).

### The negative letter count on \(g\) is two

Write \(V,J_1\) for the positive and negative letter counts
on \(g\) before the center, and \(V',J_1'\) on \(h\).
Here \(J_1'\equiv2\bmod6\). The count two with center one
has already been handled by reduction to \(b^Q\).
Thus \(J_1'\ge8\). A pure piece or one positive letter on
\(h\) gives \(\theta_h\le1\) since respectively
\(4/Q\le1/2\) or \((J_1'+4)/(2J_1'-1)<1\).
In fact
\[
                -1<\psi_h<1,\qquad (N'+1)/Q\le12/29.                 \tag{6}
\]
For the first bound use \(T_h\le2Q-2\) and
\(T_h\ge N'+1\). For the second, if \(V'\ge3\),
the [shear estimate](four-strand-exchange-detection.md#representatives-and-the-two-ends-of-the-polynomial)
gives \(Q\ge J_1'+V'(J_1'-1)\ge4N'-15\).
If \(V'=2\), a single positive run gives
\(\theta_h\le(2J_1'+4)/(3J_1'-2)\le1\), so there are two.
The product term adds at least \(J_1'-2\) to \(Q\),
giving \(Q\ge4J_1'-4\). These imply (6).

Writing \(e_g=l_g+u_g\), (4) requires
\[
             1<-\eta_g(e_g-2-\psi_h)/q+(N'-\psi_h)/Q.                  \tag{7}
\]
Suppose \(J_1\ge3\). A pure \(g\) with \(\theta_g>1\) must
have \(q=3,\ u_g=3,\ \eta_g=-1\). A mixed one of length at
most four requires \(V=1,\ J_1=3,\ u_g=4,\ \eta_g=-1,\ q=5\).
Both have \(\psi_g=0\) and contribute at most \(2/5\)
to (7). Otherwise \(q\ge2N-3,\ N\ge5\), and
\(6-N\le e_g\le N\) by \(u_g\ge3,\ l_g\le0\).
Thus the first term of (7) is at most \((N-1)/(2N-3)\le4/7\),
again impossible since \(4/7+12/29<1\).
This proves the claim.

### The third coefficient fixes the upper degree

Thus \(g\) has form \(B_0 a^{q-2} B_0\) before the center.
Here \(B_0=b^{-1}\), \(q=N,\ l_g\le-2\). Put \(u=u_g\)
and use the [coefficient lists](four-strand-exchange-detection.md#representatives-and-the-two-ends-of-the-polynomial)
in \(X=1/y\). Let \(k_h\) count positive runs on \(h\),
\(z_h\) unit negative ends, and \(I_h\) the initial negative length.
The linear term of the corrected product in (1) gives
\[
                        z_h=1+\eta_g[u=3].
\]
The coefficient of \(d^2\tau\) at \(U-1\), divided by \(\delta\),
is
\[
                  k_h-1-\eta_g[u=3]=-[I_h=1].                         \tag{8}
\]
Indeed by (3) the first expression is the linear coefficient of
\((1-X)H_g H_h-P E_g\), where \(P=1-X+X^2\), since the
constant cancels. The second follows by comparing
\(H_g H_h+X E_g E_h\) with \(P(C_g T_h+X T_g C_h)\)
in \(S+N_0-pZ_0\), using \(T\) here for a coefficient list.
At \(u=3\) the negative sign on \(g\) makes the left side
of (8) positive. The positive sign requires \(z_h=2\), hence
\(k_h\ge2\) by \(J_1'\ge8\), whereas (8) gives \(k_h=1\).

Thus \(u\ge4,\ k_h=z_h=1,\ I_h\ge2\).
Before the center write \(h=B_0^j a^v B_0\), with \(j\ge7\).
Now
\[
        Q=(v+1)j+1,\qquad
        \theta_h=1+(v+3-j)/Q,\qquad v\ge j-2\ge5 .
\]
Modulo \(X^4\) the explicit shear formulas give
\[
     H_g=\frac P{1-X},\quad E_g=\frac1{1-X},\qquad
     H_h=E_h=\frac P{(1-X)^2}.
\]
For \(g\) these use \(q-2=u-3m\ge4\), where \(m\le0\)
is its central exponent. For \(h\), use (10) of the
coefficient calculation with \(s_j,s_v\) both equal to
\(1/(1-X)\) through this order.

The corrected product now reads
\[
        (P+\eta_g X^{u-2}(1-X))\,P
                    \equiv P-X(1-X)^2\pmod{X^4}.
\]
Subtracting \(P^2\) on the right gives \(X^3(1-X)\).
Consequently \(u=5,\ \eta_g=1\).
Then (4) and \(\theta_g=2-4/q\) require
\[
        q>\frac{4Q}{v+3-j}>4j,\qquad
        \frac{2(u-3)}{q+1}=\psi_h=\frac{2(j-1)}{(v+1)j}.
\]
In particular \(v+1=(q+1)(j-1)/(2j)\).
But \(e=2u-q+v+j\ge5\), so
\[
              q\le 5+v+j < 5+j+q/2 .
\]
This contradicts \(q>4j\) for \(j\ge7\), completing the proof.
