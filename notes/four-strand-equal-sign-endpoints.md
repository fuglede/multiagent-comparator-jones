# Detection for large corrected span with two last crossings

**Theorem (paper proof, using the earlier certificates).** Let \(g,h\)
be arbitrary three-braids and consider \(g c h c\), where \(c\)
is the positive last generator of the four-strand braid group.
Suppose
\[
  \operatorname{span}\big((D_g+y^2)(D_h+y^2)\big)\ge18 .
\]
If the closure is a knot with unit Jones polynomial, it is trivial.
For two negative occurrences apply the same test to the mirror.

Use the [equal-sign equations](four-strand-equal-sign.md) and the
[notation and reflection](four-strand-equal-sign-interior.md#conventions-and-reflection)
of the interior proof, with run lengths and counts denoted as
in the [exterior proof](four-strand-equal-sign-exterior.md).
We may assume \(q,Q\ge3\) by [unit-entry detection](four-strand-equal-sign-unit-entry.md).
In particular both alternating lengths \(N,M\) are at least three.

Write \(W\) for the span in the theorem and \(T\) for the top degree
of the product. Since the right side of (2) is zero or has span
at most twelve, the same comparison as in the exterior proof gives
\[
                 2T=W+w+1
\]
and matching coefficients through distance two from the ends.
In particular \(T\ge7\), or \(T\ge14\) in reflected coordinates.
This also puts the \(K\) of (5) below the coefficients we will use.

The intervals are those of \(D\) before addition of \(y^2\).
The [interior theorem](four-strand-equal-sign-interior.md)
and [exterior theorem](four-strand-equal-sign-exterior.md)
leave only the following cases, up to reflection and cycling.

* \(u_g=2,\ l_h<2<u_h\).
* \(u_g\le2,\ l_h\ge2\).

Indeed if both maxima are at most two then \(T\le4\), and reflection
handles both minima at least two.

## End coefficients at 2

For \(u_g=2\), let \(\lambda\) be the number of degrees lost at
the top on adding \(y^2\), and let \(r_g\) be the new leading
coefficient divided by \(\epsilon\). If \(\epsilon=1\) then
\((\lambda,r_g)=(0,2)\). Otherwise \(V=2-3m\ge5\) since \(m\)
is odd, and
\[
  (\lambda,r_g)=
   \begin{cases}
     (1,k_g+1-z_g)& k_g+1-z_g>0,\\
     (2,1)& k_g=1,\ z_g=2 .
   \end{cases}
\]
This follows from (8) and (10) of the
[exchange proof](four-strand-exchange-detection.md#representatives-and-the-two-ends-of-the-polynomial).
For the second row, substituting \(B a^V B\) in (10) gives
\([X^2]H_g=1\). Reflection gives the rule for \(l_h=2\), with
\(\mu\) the loss at the bottom and \(r_h\) the ratio there.

## One endpoint and one interior

Write \(v=u_h\). Matching the leading coefficients gives
\(\epsilon=-1,\ r_g=1\). Thus
\[
   T=v+2-\lambda,\qquad i+k=-3-\lambda,\qquad
                   e_h=N+w+\lambda-3 .
\]
In (5) the top degree on the right is \(v+4\) from \(D_h\),
since the first term has degree \(v+4-\lambda\).
The left degrees are \(v+5+i,v+5+k\), with no leading cancellation.
Take \(i=-1,\ k=-2-\lambda\) by reversal. Then (11) reads
\[
     (3+2\lambda-2x)(1-2z)
                 =(1-2/q+2s/Q)^2+2\sigma s/(qQ).
\]
Here \(q\ge7\) and \(Q\ge M\ge5\) since \(v\ge6\).
The right side is positive, so \(z<1/2\).
The last run of \(g\) and first run of \(h\) have length at least
two. The end coefficient table now forces \(\lambda=1\) and
\[
     g=Z^m B a^{n-1} B^j,\quad n\in\{6,12,\ldots\},\quad j\ge2,
     \qquad q=nj+1,\quad a=q-j,\quad d=n .
\]
We have \(N=n+j,\ \psi_g=-2/j\). At \(j=2\), \(z<1/2\) gives
\(A/Q<1/(2q)\), so \(Q>2q\). The left side of (11) is then less
than \(5/q\), while the right side is at least
\((1-3/q)^2-1/q^2>5/q\) for \(q\ge13\).

Assume \(j\ge3\). We show \(l_h=1,\ s=1\).
In the series of the [coefficient calculation](four-strand-equal-sign.md#the-four-coefficients),
(2) gives
\[
           E_g(E_h+sX^{2-l_h})
                   \equiv ((H_g-1)/X) H_h\pmod{X^3}.
\]
Divide (5) by \(-s y^{v+4}H_g H_h\) and substitute this congruence.
Modulo \(X^3\) we get
\[
 P^2(1+X)\frac{C_g T_h+X^2 T_g C_h}{H_g H_h}
 \equiv R\left(R-\frac{X}{H_g}-
                   sP X^{3-l_h}\frac{E_g}{H_gH_h}\right).
\]
Indeed the numerator inside the bracket before substitution is
\(P X E_g E_h + X H_g H_h+(1-X)^2H_h\).
As \(j\ge3,\ I_h\ge2\), (6) shows that the quadratic coefficient
on the left is \(2+[I_h=2]\). On the right it is \(3-s[l_h=1]\).
The linear coefficient of the preceding congruence from (2) gives
\(s[l_h=1]=2-z_h\), since \([X^2]H_g=2\).
As \(z_h\le1\), this proves the claim and gives
\(I_h\ge3,\ L_h=1\).

It follows that \(J'=3m'-1\ge5\) since \(m'\) is even, and
\(e_h=M+2\). Equation (12) gives
\[
  \psi_h=-1+2/j-\frac{\delta}{(q-1)(Q+1)},\qquad
  \tau_h=(2-2/j)Q+3-2/j-M+\frac{\delta}{q-1}.
\]
If \(V'=1\), then \(Q=2M-3,\ \tau_h=M+1\), giving
\(\psi_h=-1/(M-1)\). This contradicts the first equation since
\(M\ge6,\ q\ge19,\ Q\ge9\).
If \(V'\ge2\), the shear bound gives
\[
     Q\ge2M-3+(V'-1)(J'-3)\ge3M-8 .
\]
From (11), the arithmetic mean of the positive factors gives
\(x+z\le 2+2/q-2/Q+1/(qQ)\). Indeed the square root differs
from \(1-2/q+2/Q\) by less than \(2/(qQ)\), and \(qQ(x+z)\)
is integral. Substituting \(a,d,\tau_h\) yields
\[
 \left(1-\frac1j-\frac{j+2+1/j}{nj+1}\right) Q
       \le M-5+2/j-\frac{\delta}{q-1}+\frac1q .
\]
The coefficient of \(Q\) is at least \(22/57\), its value for
\(n=6,\ j=3\), since \((1+1/j)^2/(n+1/j)\) decreases with \(j\).
The right side is less than \(M-3\), while
\((22/57)(3M-8)>M-3\) for \(M\ge7\). This finishes the case.

## Opposite sides of 2

Put \(t=2-u_g,\ r=l_h-2,\ v=u_h\), both distances nonnegative.
Reflect both pieces and cycle if needed to take \(t\ge r\) when
one distance is positive. Write \(\lambda,\mu\) for the endpoint
losses defined above, using zero loss at positive distance.
Then \(T=v+2-\lambda\) and
\[
               i+k=t-r-3+\mu-\lambda .
\]
In (5) the first term has degree \(v+4-r+\mu-\lambda\),
the \(D_h\) term has degree \(v+4\), and the \(S\) term has
degree \(v+3-t\). The left degrees are \(v+5-t+i,v+5-t+k\).

If \(t,r>0\), it follows that \(i=t-1,\ k=-2-r\) after reversal.
The factors of (11) have product below \(-1\), as \(x<2,\ z>0\).
The right side is at least \(-2/(qQ)\).

If \(t>0,\ r=0\), the high coefficient of \(G_g G_h\) is \(s\)
and the low coefficient is \(\epsilon s r_h\), so
\(\epsilon=1,\ s=-1,\ r_h=1\).
Here \(J'=3m'-2\ge7\) since \(m'\) is odd, and \(\mu=1\)
if \(h\) is mixed, \(\mu=2\) if pure, by the low coefficient
\([X]E_h=k_h\). The first term of (5) dominates, giving
\(i=t+\mu-1,\ k=-2\).
The right side of (11) is positive as \(Q\ge7\), so \(x>3/2\).
Neither piece can be pure, since \(a/q=1/q\) or \(D/Q=1/Q\)
would prevent this. Thus \(\mu=1\).
Now \(\psi_h=1-b_h/(Q-1)\) since \(e_h=M+4\), and (12) gives
\[
       ((t-1)(q-1)+b_g)(Q-1)+b_h(q+1)=\delta .
\]
The two summands are nonnegative. Since \(Q\ge7\), this forces
\(t=1\). Then \(V=1\) or \(V\ge7\), and the latter is impossible
by \(b_g\ge(V-1)(J-1)\). Also \(V'=1\) by \(J'\ge7\).
But a piece \(B^I a B^L\) has both diagonal ratios at most
\(2/3\), again contradicting \(x>3/2\).

Finally take \(t=r=0\) and arrange \(\lambda\ge\mu\) by reflection
and cycling. Matching coefficients requires \(r_g=r_h\).
If \(\lambda=\mu\), then \(i+k=-3\), so the left has degree
at least \(v+4\) and a unique leading summand. On the right
the coefficient at \(v+4\) divided by \(\epsilon s\) is
\(1-\epsilon\), either zero or two. Both are impossible.
If \(\lambda>\mu\), the \(D_h\) term dominates and forces
\(\epsilon=-1,\ i=-1,\ k=-2+\mu-\lambda\).
The table allows \(\mu=0,\lambda=1\) when \(r_g=r_h=2\),
or \(\mu=1,\lambda=2\) when \(r_g=r_h=1\).
In the second case \(g\) ends in a single \(B\), contradicting
\(z<1/2\) from (11) with \(q,Q\ge7\).

It remains to exclude \(\mu=0,\lambda=1,\epsilon=-1,s=1\).
Here \(J'=3m'-2\ge4\) is even, so \(h\) is mixed by oddness of
\(Q\), with \(Q\ge2M-3\ge7\). Again (11) gives \(z<1/2\), so
\(L_g\ge2\). The condition \(k_g+1-z_g=2\) leaves either one
positive run with both end lengths at least two, or two positive
runs with a single initial \(B\). Thus \(J\ge4,\ V\ge5\).
In either case \(q\ge3N-3\). For the first use
\(q=J+V I_g L_g\ge J+2V(J-2)\), and for the second
\(q\ge 2VJ-3V+2\) by the two-run shear bound.
In particular \(q\ge25\) by oddness.

Let \(U=(\tau_g+N-1)/(q-1)\) and \(Y=(\tau_h+M+1)/(Q+1)\).
Equation (12) reads \(U+Y=3+\delta/((q-1)(Q+1))\).
Since \(d/q<1/2,\ a/q<1\), we have \(U<2\) by \(q\ge3N-3\).
Thus \(Y>9/10\). The same arithmetic mean bound as in the
one-interior case gives
\[
  1\le\frac{N+1+U}{q}+\frac{M-1-Y}{Q}
                   +\frac1{qQ}+\frac8{(q-1)(Q+1)} .
\]
But \((N+3)/q\le1/2\) since \(N\ge9\), and
\((M-1-Y)/Q<1/2-2/(5Q)\) since \(Q\ge2M-3\).
The remaining error is at most \((1/25+8/24)/Q<2/(5Q)\).
This contradiction completes the proof.
