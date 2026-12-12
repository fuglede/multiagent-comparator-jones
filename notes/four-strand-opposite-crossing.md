# One long negative power and one positive crossing

**Theorem (paper proof).** Use \(a,b,c\) in order in the
four-strand braid group, and let
\(g,h\) be arbitrary three-braids on \(a,b\). Consider
\[
                        g c^{-n} h c,\qquad n\ge6.
\]
If the closure is a knot with unit Jones polynomial, it is the
unknot. The same holds for the mirror.

Assume the Jones and knot hypotheses.
The [power quotient test](four-strand-power-quotient.md) and,
at six, the [cube-root derivative](four-strand-cube-derivative.md) give
\(w\in\{1,3,-1\}\) without changing the displayed signs.

## The change in the trace comparison

Use the notation of the [positive-power proof](four-strand-one-long-power.md#the-two-traces).
Equations (1)–(5) there are algebraic, so put \(k=-n\),
\(e=n+w-1\ge4\). In particular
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
[guide](four-strand-run-guide.md). When \(n=6,\ -5\le j\le-2\),
the power quotient test at five excludes every case except
\(j=-4\). We handle this exception next.

### A fourth inverse power when \(n=6\)

Take \(g=B_0^4\), moving all outside powers onto the other piece
\(h\), where \(B_0=b^{-1}\). The integral trace of \(h\) is
\(-e-1\) by (5) of the positive-power proof with \(\lambda=-4\),
and \(A=4(e+3)\). Thus \(e=4\) fails \(A\equiv\epsilon\bmod5\).
In the remaining cases the upper right entry of \(M_h(1)\)
is \((R+e+3)/4\), since multiplying by \(B_0^4\) adds four
times that entry to the trace. Equation (2) gives
\[
   \begin{array}{c|c|c|c}
     e&A&R&(R+e+3)/4\\ \hline
     6&36&43&13\\
     8&44&53&16
   \end{array}
\]
The special feature of this power is
\[
 G_g=y^2+1+y^{-1}+y^{-2}+y^{-4}=y^{-2}\bar G_g.
\]
Cancel it from (1), giving \(G_h=y^{e+5}\bar G_h\).
Since the exponent sum of \(h\) is \(e+4\), we have
\[
       \operatorname{tr} M_h=(y^{e+3}-y^2)/d=-y^2[e+1]_y .
\]
Apply the [quadratic form reduction](four-strand-one-long-power.md#the-noncentral-negative-crossing)
with \(r_0=e-1=5,7\). The span \(r_0+1\) and absolute
trace \(r_0+2\) force cyclic shear counts \(1,r_0\).
For the word \(a^{r_0}B_0\), the center has exponent one.
The form \(F(x,y)=x^2-r_0xy-r_0y^2\) must represent
the positive entry 13 or 16 respectively, with a primitive pair.
But the smallest two reduced values at \(y=1\) are
\(r_0+4,2r_0+9\), strictly straddling the target, and
\(y\ge2\) gives at least \(4(r_0+4)\).
For \(a B_0^{r_0}\) the center would have exponent
\((r_0+2)/3\), forcing \(r_0=7\). The target for the form
is now \(-16\), forcing \(y=1,\ x(7-x)=9\), impossible.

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
But \(e=2u-q+v+j\ge4\), so
\[
              q\le 6+v+j < 6+j+q/2 .
\]
This contradicts \(q>4j\) for \(j\ge7\), completing the proof.

## At least one interval starts at or above two

**Proposition (paper proof).** Suppose both absolute entries are
at least two and at least one of \(l_g,l_h\) is at least two.
Then the knot is trivial.

Use \(x=\alpha_g+\gamma_h,\ z=\gamma_g+\alpha_h,\
\Delta=\eta_g/q+\eta_h/Q\), as in (12) of the positive-power proof.
In particular
\[
  A_*=2-I-J'-\theta_g-\theta_h,\qquad
  R_*-A_*=(x+J')(z+I)-(1+\Delta)^2.                                   \tag{9}
\]
Again \(I+J'\ge-1\) forces \(A_*<0\).

A useful observation is that
\[
    I\ge1,\quad J'\le-2,\quad
    (I\le4\ \text{or }J'<-2\ \text{or }x\le3/2)                       \tag{10}
\]
is impossible. Put \(c_0=-2-J'\ge0,\ \xi=1/q+1/Q\).
Then \(2-x,z\ge\xi\) and \(1+\Delta\ge1-\xi\). Hence by (9)
\[
 A_*-R_*\ge(c_0+\xi)(I+\xi)+(1-\xi)^2
            =c_0 I+1+(I+c_0-2)\xi+2\xi^2 .
\]
This is positive. By (2) we must have \(A_*<0\), so
\(A_*-R_*\le -A_*/4\le(I-c_0)/4\). For \(c_0>0\) this
is impossible. For \(c_0=0\) the lower bound is at least
\(7/8\) for \(I=1\) and strictly greater than one for \(I\ge2\).
This excludes \(I\le4\). Also \(x\le3/2\) gives
\(A_*-R_*\ge I/2\) directly.

### Just one such interval

Take \(l_g<2,\ l_h\ge2\), using the
[coefficient table and degree comparison](four-strand-one-long-power.md#a-lower-degree-at-or-above-two)
with
\[
      s=\deg G_g-u_g,\quad t=l_h-\min\deg G_h,\quad
      b=\max(0,-t),\quad m=s+b,\quad I+J'=s-t-1.
\]
Only the change from \(V_0\) to \(\tau\) differs. The degrees
of the terms of \(p d V_0\), relative to \(U\), are at most
\(\max(-1,m)\), with the two potentially leading terms having
degrees \(-1,m\) and coefficients \(-\delta,-\eta_g\).
This follows from \(e=U+l_g+l_h+s-t-3\) as before.
By (3) the corresponding degrees for \(d^2\tau\) are
\(0,m+1\), with signs reversed. Also \(N_0\) has relative
degree \(s-t-1\).

If \(m\ge0\), then \(d^2\tau\) leads above both \(S,N_0\).
Thus
\[
      \eta_h=-1,\qquad I=1+m,\quad J'=-2-\max(0,t).
\]
By (10) we need \(t\le0,\ m\ge4\).
But then \(t<0\) by the negative sign, \(1\le b\le2\),
\(s\ge2\), and \(\eta_g=1\) by matching leading coefficients.
Equation (17) of the positive-power proof applies verbatim,
giving \(\psi_g-s\ge0\). This contradicts the shear bounds
following (13) there, which give \(s-\psi_g>0\) for \(s\ge2\)
after removing the pure powers \(B_0^q\).

Suppose \(m=-1\). Then \(s<0\) and the coefficient at \(U\)
of \(d^2\tau\), divided by \(\delta\), is \(1+\eta_h\).
If \(t\ge0\), the sign \(\eta_h\) is positive by the table,
so \(pZ_0\) would lead with negative normalized coefficient.
Otherwise \(s=-2,\ t=-1\), and the coefficient vanishes.
Thus \(I=0,\ J'=-2\). But \(A_*=4-\theta_g-\theta_h>0\)
using (2) to exclude zero, while
\(R_*-A_*=(x-2)z-(1+\Delta)^2<0\).

It remains to consider \(m=-2\). Then \(s=-2,\ u_g=2\),
and \(g\) has the loss-two form with \(q=N\ge7\), sign
negative and both diagonal ratios \(1-1/q\). The leading
coefficient match requires \(t>0,\ \eta_h=1\). Thus
\(\psi_g=-2=s\), and \(f=a Z\,\operatorname{mirror}(h)\,a\)
has upper degree \(2-t\) and satisfies \(t-\psi_f=0\),
by \(\psi_g+\psi_h=s-t\). The equality cases after (13) of
the positive-power proof give just
\[
         t=1,\ f=B_0^i a B_0^j\ (i,j\ge1),\qquad
         t=2,\ f=B_0^Q .
\]
For \(t=1\) the two ratios on \(f\) are at most \(2/3\).
For \(t=2\) both equal \(1/Q\).

Here \(S\) and \(d^2\tau\) agree through the first two
coefficients. Indeed in \(d^2\tau/(\delta y^U)\) the direct
product contributes \((1-X)^2 H_g H_h/P\) by (1) and (3),
and the reciprocal \(D_g\) term adds \(X\) modulo \(X^2\).
All other terms are lower since \(l_g\le-5,\ U\ge8\).
Hence \(I\le-2\). Since \(I+J'=-3-t\), this means
\(I=-2,\ J'=-1-t\). Now \(A_*>0\) requires
\[
              (2-z)(1+t-x)>(1+1/Q-1/q)^2 .
\]
Reflection complements the two ratios on \(f\), so for \(t=1\)
both factors are at most \(2/3+1/7<1-1/7\). For \(t=2\)
the left side is \(\xi(1+\xi)\), smaller than the right
by \(1-3/q+(1-4/q)/Q>0\).

### Both intervals start at or above two

For each piece let \(t_g=l_g-\min\deg G_g\), and similarly
on \(h\). Both high coefficients are unchanged.
The two low coefficients divided by their signs must have
product one. In particular neither \(t_g\) nor \(t_h\) can be
zero, as addition at degree two would double a coefficient.
A negative \(t_g\) requires negative sign, with \(t_g=-1\)
for a mixed piece with one positive run, or \(t_g=-2\) for
a pure piece. In both cases the negative count is at least seven.
We have
\[
    e=U+l_g+l_h-3-t_g-t_h,\qquad
    I+J'=-1-t_g-t_h,\qquad \psi_g+\psi_h=-t_g-t_h .
\]
To read the high terms in (1), combine the three terms
involving \(y^e\) as
\[
                    -p y^e(\bar G_g+\bar G_h-y^{-2}).
\]

If both changes are positive, then \(\delta=1\) and
the parenthesis starts with \(y^{-2}\) at infinity.
So \(d^2\tau\) leads at \(U+1\) with coefficient one,
impossible since \(pZ_0\) would have negative normalized
coefficient. If both changes are negative, then
\(\delta=1\) and the parenthesis starts with \(-y^{-2}\).
Thus \(I=1-t_g-t_h\le5,\ J'=-2\), excluded by (10) since
at five both pieces are pure and \(x\le1\).

Finally take \(t_g=-b<0,\ t_h=t>0\).
Here \(\eta_g=-1,\ \eta_h=1\) and the parenthesis becomes
\(\bar G_g+\bar D_h\), starting with terms
\(-y^{-2-b},y^{-2-t}\) respectively.
For \(t>b\), \(d^2\tau\) leads at \(U+1\) with coefficient
\(-1=\delta\), again impossible. For \(t<b\), we have
\(b=2,\ t=1\), so it leads at \(U+2\) with coefficient one,
forcing \(I=2,\ J'=-2\), excluded by (10).

For \(t=b\), (4) holds. Thus \(g\) cannot be pure since
\(4/q\le4/7\). With a single positive run and at least
seven negative letters we have \(q\ge2N-3\), \(N\ge8\),
\(\psi_g=1-B_{1,g}/(q-1)\le1\), and \(\psi_g>-2\) by
\(T_g\le2q-2,\ e_g=N+4\). But then
\[
      \theta_g+\theta_h
        =2+(N+2+\psi_g)/q-(N'+4+\psi_h)/Q
        \le2+(N+3)/(2N-3)<3 .
\]
This contradiction proves the proposition.

## Finishing the nonunit entries

**Proposition (paper proof).** Suppose both absolute entries are
at least two. Then the knot is trivial.

It remains to consider \(l_g,l_h<2\) with \(u_g\le2\).
Put \(s=\deg G_g-u_g\) and similarly \(s_h\).
If \(u_h\le2\), then
\[
        e=(2u_g-N+s)+(2u_h-N'+s_h)-3\le1
\]
since \(s\le2-u_g\) and likewise on \(h\). Thus \(u_h>2\)
and \(s_h=0\). We have \(I+J'=s-1\).

At \(u_g=2\), doubling the top coefficient is impossible,
so \(\eta_g=-1,\ s=-1,-2\). For \(s=-1\) we have
\(A_*=4-\theta_g-\theta_h>0\), whereas the arithmetic
mean bound gives \(R/A\le(2-I-J')/4=1\), contradicting (2).
For \(s=-2\) we have \(q=N\ge7\), both ratios on \(g\)
equal \(1-1/q\), and \(A_*>0\). Now \(d^2\tau\) leads
at \(U\) with coefficient \(\delta\) from \(dS/y^2\)
by (1) and (3), since \(l_g\le-5,\ l_h\le1\).
Thus \(I<0\), giving \(I=-1,\ J'=-2\).
By (2) and (9),
\[
                    (2-x)(1-z)>(1+\Delta)^2 .
\]
This requires \(\alpha_h<1/q\), so \(Q>q\). But the left
side is at most \((1+1/q)/q<(1-2/q)^2\).

### Below two

Now \(s=2-u_g>0\). The leading comparison gives \(\eta_g=1\).
The [distance bound](four-strand-one-long-power.md#below-two)
applies since (4)–(5) of that note are unchanged. Thus
\[
   s\le2,\qquad A_*<0,\qquad
   \psi_h=s-\psi_g=\frac{(s-1)(q-1)+B_{1,g}}{q+1}\ge0,
       \qquad B_{1,g}=T_g-N-1.                                        \tag{11}
\]
Here the pure \(B_0^q\) was already removed. Write \(V,J_1\)
for the counts on \(g\). Then \(V\equiv2-s\bmod6\).
We have
\[
                 e=1-s-N+u_h+l_h,\qquad u_h\ge6 .
\]
In fact \(N\ge3\), and \(N\ge8\) for \(s=2\).
Use \(k_g,k_h\) for the positive run counts and \(z_g,z_h\)
for the numbers of unit negative ends. We use \(I_g,L_g\)
for the initial and final negative lengths, and likewise on \(h\).

To read \(d^2\tau\) from (1), here are the only contributions
at or above \(U-1\), with degrees measured relative to \(U\)
and coefficients divided by \(\delta\). The entries list the
starting terms of each series.

| From \(p d V_0\) | Relative degree in \(d^2\tau\) | Series starting there |
|---|---|---|
| \(dS/y^2\) | \(0\) | \((1-X)^2 H_g H_h/P\) |
| \(D_h/y\) | \(s-2\) | \(-(1-X)H_h/P\) |
| \(-p y^e\bar D_g\) | \(s-1+l_h\) | \(\eta_h(1-X)E_g\) |

Indeed these follow by multiplication by \(yd/p\), and the
term from \(-p y^{e-2}\) starts at relative degree
\(l_h-N-1\le-3\). The error in (3) misses the displayed
range since \(\deg(d^2\tau)\le U+2,\ n\ge6\).
The degree of \(N_0\) relative to \(U\) is \(s-1\).

### Excluding \(l_h=1\)

In this case \(d^2\tau\) leads at \(U+s\), above \(S,N_0\).
Thus \(\eta_h=-1,\ I=s,\ J'=-1\). As before \(J_1'\ge8\).
For a pure \(h\), (2) and (9) give the contradiction
\[
 (1-1/Q)^2-(3+1/Q)/Q
       \le A_*-R_*\le -A_*/4\le3/8
\]
since \(Q\ge8,\ \theta_h=4/Q,\ x,z\le1+1/Q\).
The lower bound equals \(3/8\) at eight and increases.
The upper bound is strict since \(\theta_g<2\) at positive sign.

For mixed \(h\), \(\psi_h<1\), so \(s=1\) by (11)
since \(s=2\) gives \(B_{1,g}\ge5\).
The linear term of the corrected product gives
\(k_g+z_h=3\). The next comparison gives
\[
                          k_h+1=[I_g=1]+[L_h=1].
\]
Indeed at \(U\) the normalized coefficient of \(d^2\tau\)
is \(2-k_g\) by the table. Both \(S,N_0\) start at \(U\),
so \(k_g=[X](P C_g T_h)\).
Thus \(k_h=z_h=1,\ k_g=2\). Write \(V=v_1+v_2\ge7\).
Both ends of \(g\) cannot be unit since that would give
\[
                B_{1,g}-(q+1)=j(v_1v_2-2)-4\ge0
\]
for internal negative length \(j\), contrary to (11).
Thus \(J_1\ge4\), and
\[
     q\ge J_1+V(J_1-1)+(V-1)(J_1-2)=2VJ_1-3V+2 .
\]
But \(\theta_g+\theta_h>2\) now implies
\[
        1<(N-1+\psi_h)/q+(N'-\psi_h)/Q
                    \le11/37+9/15 ,
\]
using \(N/q\le(7+4)/(5\cdot7+2)\) and \(Q\ge2N'-3\).

### Lower degrees at most zero

Take \(s=2\) first. Then \(\psi_h>1\), so \(h\) is pure.
The sign must be negative, since with positive sign we
would have \(\psi_h=(Q+2-u_h-l_h)/(Q+1)<1\).
If \(l_h=0\), the table gives \(d^2\tau\) leading at \(U+1\)
with normalized coefficient \(-1\). Then \(pZ_0\) would
start with coefficient \(2\delta\), impossible since
\(I+J'=1\). For \(l_h<0\), \(N_0\) leads alone, so
\(I=1,\ J'=0\). The first two comparisons in
\[
                 (1+X^2 H_g)H_h\equiv E_g E_h\pmod{X^3}
\]
give \(k_g=1,\ [X^2]E_g=1\), forcing both ends of \(g\)
to be unit. Thus \(x=z=1-\Delta,\ \Delta=1/q-1/Q\).
But \(A_*-R_*=5\Delta-1<0\) since \(q\ge8\), contrary
to (2).

Now \(s=1\). The table and \(A_*<0\) require
\[
              l_h=0,\quad\eta_h=-1,\quad
              I=J'=0,\quad N'=N+e\ge N+4 .
\]
Indeed the normalized coefficient at \(U\) is
\(1+\eta_h[l_h=0]\), which must vanish. Then both \(S,N_0\)
lead there. We have \(\theta_g+\theta_h>2\), and
\[
                        k_g+z_h=2,\qquad k_h+1=z_g+z_h .                \tag{12}
\]
The first is the linear corrected product comparison.
For the second, the table gives \(k_h+1-z_g-z_h\) at
\(U-1\). But this coefficient is zero from
\[
         H_g H_h+E_g E_h-P(C_g T_h+T_g C_h)
\]
by the linear formulas.

A pure \(h\) gives \(Q=N'\ge9\) by \(Q\equiv3\bmod6\)
and (12) gives \(z_g=1\). But then
\(\theta_g+\theta_h\le3/2+4/9<2\).
For mixed \(h\), \(k_g=2\) would require both ends on \(g\)
unit by (12), which contradicts (11) exactly as above.
Thus \(k_g=z_h=1,\ z_g=k_h\).
If \(z_g=2\) then \(q=N\equiv3\bmod6\).
At \(q=3\) we would have \(\theta_g=2/3,\ \psi_h=0\).
But two positive runs and one unit end on \(h\) require
\(J_1'\ge9\) by \(J_1'\equiv3\bmod6\).
Hence \(Q\ge2V'J_1'-3V'+2\ge3N'-6\), giving
\(\theta_h=1+(N'-2)/Q\le4/3\).
For \(q\ge9\) both diagonal ratios on \(g\) would be
\(1-1/q\). Thus (2) and (9) give
\[
  (1-1/q)^2+(1-1/q)(\alpha_h+\gamma_h)
        \le xz<(1+1/q-1/Q)^2 .
\]
This implies \(\alpha_h+\gamma_h<4/(q-1)\le1/2\), contrary
to the unit negative end on \(h\).

### An unbounded family of reductions

Both pieces now have a single positive run and just one unit
negative end. Write \(v,v'\) for the positive lengths and
\(j,j'\ge2\) for the longer negative lengths. By (11),
\[
            \frac{(v-1)j}{(v+1)j+2}=\frac{2(j'-2)}{(v'+1)j'} .
\]
For \(v\ge7\), the left side is at least \(2/3\), forcing
\(v'=1,\ j'=v+1-(v-1)/(j+1)\), contrary to \(N'>N\).
Thus \(v=1,\ j'=2\), and
\[
      q=2j+1,\quad Q=2v'+3,\quad A=(Q-q)/2=e=v'-j+1
\]
by (9). In particular \(n-1\mid w-\epsilon\) by (2),
so \(w=\pm1,\ R=e+1\).

Arrange \(g=B_0^j a B_0\) by reversal. There are two
possibilities for \(h\), namely \(Z B_0^2 a^{v'} B_0\)
and its reversal. Substituting the diagonal pairs
\((2,j+1)\) and \((v'+1,2v'+1)\) or \((2v'+1,v'+1)\)
in (9) gives \(R=0\) or \((j-1)v'\), respectively.
Thus we need the reversal and
\((j-2)(v'+1)=0\), giving \(j=2,\ v'=e+1\).

In the original braid both outside powers are \(a^{-1}\).
We may take the displayed orientations with the long negative
power after \(g\) or after \(h\), since the comparison did not
choose its location. For the first order use
\[
  g a^{-1}=B_0^3 a^{-1}b,\qquad
  h a^{-1}=B_0 a^{v'+1} b^2
\]
by the braid relation and \(Z B_0^2=a b^2 a\). Then
\[
  g a^{-1} c^{-n} h a^{-1} c
     = B_0^3 c^{-1} a^{-1} B_0^n a^{v'+1} c b^2 c
\]
using \(b c^{-n} B_0=c^{-1} B_0^n c\).
For the other order replace \(c^{-n}\) in this calculation
by \(c\), leaving the final \(c^{-n}\) in place.
Now \(a^{-1}B_0^n a^{v'+1}=b a^{-n} B_0 a^{v'}\).
Thus in the first order we have two large opposite powers of
the **first** generator. In the other order we instead obtain
\(a^{-1} b a^{v'+1}=b a B_0 a^{v'}\).
The [opposite-power theorem](four-strand-opposite-powers.md)
applies in the first order since \(n\ge6,\ v'\ge5\).
In the second order we have two positive powers \(1,v'\)
of the first generator and \(w=\pm1\), exactly the
[positive single-crossing theorem](four-strand-one-long-power.md)
when \(v'\ge6\). At \(v'=5\) the intervening piece \(B_0\)
is a noncentral negative crossing and \(w=-1\). The
[noncentral proof](four-strand-one-long-power.md#the-noncentral-negative-crossing)
applies directly since its parameter is \(5+2=7\) and
the formulas \(A=e_{\rm new},\ R=e_{\rm new}+1\) there follow
from the algebraic identities with \(e_{\rm new}=-7\).
This proves triviality in both orders.

## Small entries

Put \(m=n-1\ge5\), so \(e=m+w\).
Use the signed entries \(\lambda,\mu\) and traces of the
[positive-power calculation](four-strand-one-long-power.md#a-zero-lower-left-entry),
including outside powers in the signed traces.

### Zero

For \(\lambda=0\) take \(g=Z^j\), with \(j\) odd by (2).
As in that calculation
\[
  A=-4\mu,\qquad ((6j-8)m-4)\mu=m(e-9)+\epsilon .
\]
Since \(4|\mu|\ge m-1\), we have \(j=1\). Otherwise
\((10m-4)(m-1)\le4(m^2+1)\), impossible.
For \(m=5\) the possible right sides are \(-26,-14,-6\),
so the only integral possibility is \(\mu=1\), reducing to
\(b\) or requiring \(\lambda=1\) by the odd unit argument below.
Otherwise \(Q=|\mu|\ge2\), so \(e>9\), since for \(e\le9\)
the right side has magnitude at most \(4m+1\).
Thus \(\mu=-Q\) and the signed trace of \(h\) is
\[
             -R-2=-4Q-2-(4Q-\epsilon)/m .
\]

Write \(l,u\) for the endpoints of normalized \(D_h\), and
\(L_0,H\) for those of \(G_h\). Its sign is positive.
Since \(G_g=y^2-y^3+y^4\), \(G_h\) is reciprocal with
\(H+L_0=e-3\). Thus \(H=u\ge5\).
The outside exponent on \(h\) is \(e-6-l-u=-3-(l-L_0)\),
so the signed trace above requires \(l-L_0\ge2\).
Hence \(L_0=2,\ l\ge4\), giving zero next coefficient at the
low end of \(G_h\), and by reciprocity at the top too.
Therefore \(h\) before the center is \(B_0^2\) or
\(B_0 a^v B_0\), by the high linear coefficient formula.
Both have trace \(2Q-2\). Thus \(Q\mid R\), contradicting
\(m R=4nQ-\epsilon\).

### Two units

Write a unit piece \(g=Z^j B_0\) after moving outside powers,
with \(\lambda=-(-1)^j\). The exponent one reduces to \(b\).
For any other odd exponent, (5) of the positive-power proof
requires \(\mu=1\). Thus two units must have like signs.
With exponents \(j,l\) and outside powers \(i,i'\),
the [two-unit formulas](four-strand-one-long-power.md#two-unit-entries)
give
\[
      3(j+l)=e+1,\qquad i+i'=-e,\qquad R=(i+2)(i'+2)-4.
\]
At signed entries one, \(A=e-8\), so \(m\mid w-8-\epsilon\),
forcing \(m=8,\ w=\pm1\), impossible modulo three.
At signed entries minus one we have \(A=e\), so \(m\mid w-\epsilon\),
giving \(w=\pm1,\ R=e+1\). Thus \((e-6)^2-40\) is a square.
The even factor pairs of 40 give \(e=13,17\) in range.
Only \(e=17\) works modulo three, and
\(\{i,i'\}=\{-4,-13\}\). Then (1) gives
\[
             d^2\tau=y^{16}+y^3-p(y^{15}+y^6).
\]
Thus \(\tau-\tau_*\) has span at most 14. This is impossible
since it is nonzero and divisible by \([n]_y\) with \(n\ge17\).
Here and below divisibility follows at the nontrivial \(n\)-th
roots directly from interpolation.

### One unit without center

Take \(g=B_0\). Again \(A=e,\ w=\pm1,\ R=e+1\).
As in the [positive-power proof](four-strand-one-long-power.md#the-noncentral-negative-crossing),
reciprocity gives
\[
         \operatorname{tr} M_h=(y^e-y^2)/d=-y^2[e-2]_y ,
\]
where \(h\) includes all outside powers. Thus the integral
upper right entry of \(h\) is \(2e+1\), since left multiplication
by \(B_0\) adds it to the trace. Set \(r_0=e-4\ge0\).
At zero the trace is \(-y^2(1+y)\), so \(h\) is conjugate
to \(Z B_0\). Indeed the nonscalar parabolic matrix is conjugate
up to sign to an integral lower shear by taking its primitive
eigenvector to the second basis vector. Its braid lift is thus
conjugate to \(Z^j B_0^a\), and comparing
\((-y^3)^j(1+y^{-a})\) gives \(j=a=1\).
For first row \((x,y)\) of the conjugator the upper right condition
is \(y^2=9\), using \(y\) locally as an integer.
Right multiplication by powers of \(B_0\) changes \(x\) by
multiples of \(y\). Thus the row reduces up to sign to
\((1,3)\) or \((1,-3)\), precisely the two rows in the
positive-target case below with \(r_0=0\).

Take \(r_0\ge1\).
The absolute trace \(r_0+2\) and span \(r_0+1\) require cyclic
shear counts \(1,r_0\), as in that proof. The central sign
is negative.

For the cyclic word \(a B_0^{r_0}\) the central exponent is
\((r_0+2)/3\) by writhe, so \(r_0\equiv1\bmod6\).
For \(a^{r_0} B_0\) the exponent is one. With
\[
        F(x,y)=x^2-r_0xy-r_0 y^2
\]
the upper right entry condition for the first row \((x,y)\)
of the conjugator is respectively
\[
             F(x,y)=-(2r_0+9),\qquad F(y,-x)=2r_0+9.
\]
Use the same reduction by the matrix \(C\) in the positive-power
proof, replacing its parameter by \(r_0\). In the second equation
the action on the pair \((y,-x)\) is by \(C^{-1}\) when the
conjugator is multiplied on the right by the cyclic word.

For positive target the reduced pair has second coordinate one,
since \((r_0+4)2^2>2r_0+9\). The two possible first coordinates
are \(-3,r_0+3\). Returning to the original row gives up to sign
\((1,3)\) or \((1,-r_0-3)\). Thus \(h\) is, up to conjugation by
a power of \(b\),
\[
             Z a^{r_0+3} B_0 a^{-3}=a^{e+1} b a^{-1}
                  \quad\text{or its reversal}.
\]
Indeed a common first row means the two conjugators differ by
a lower shear on the left, and writhe fixes the central lift.
Both give the unknot by the
[same rational tangle closure](four-strand-one-long-power.md#the-noncentral-negative-crossing):
the boxes on the first strand have exponents \(e+1,-1\),
those on the fourth have exponents \(1,-n\), each with one
middle crossing. Boundary powers of \(b\) preserve rationality.

For negative target we can assume \(r_0\ge7\), since at
\(r_0=1\) the two cyclic words coincide. Reduction gives
\(0\le x\le r_0 y,\ r_0 y^2\le2r_0+9\), so \(y=1\).
Then \((x-1)(r_0-x-1)=10\). Only \(r_0=13\) has the
required residue, with \(x=2,11\). For completeness set
\(P_x=a B_0^{x-1}\), which has first row \((x,1)\).
The two trace multiplications give
\[
 \operatorname{tr} M_{B_0 Z^5 P_x a B_0^{13} P_x^{-1}}
       = y^3+y^4+2\sum_{d_0=5}^{12}y^{d_0}+y^{13}+y^{14}
         \qquad (x=2,11).
\]
Conjugating the second piece by a power of \(b\) does not
change this trace. But now \(e=17,\ n\ge17\), so
\(\tau-\tau_*\) has span at most 15, again too short.

### One unit with nonzero even central exponent

Finally let \(g=Z^j B_0\) with \(j\ne0\) even,
\(s=3j,\ F=e-s\), and use the notation \(l,u,L_0,H\)
for the normalized other piece \(h\) as in the zero case.
Write \(\eta\) for its sign and \(\alpha,\gamma,\theta\)
for its two diagonal ratios and trace parameter. Use \(Q\ge2\).
By the [unit-entry formulas](four-strand-one-long-power.md#an-arbitrary-nonzero-even-central-exponent),
\(G_h\) is reciprocal with \(H+L_0=F+2\), and
\[
 \begin{aligned}
 I+J'&=1-s+H-u-l+L_0,\\
 A/(\eta Q)&=2-I-J'-\theta,\qquad
 R/(\eta Q)=(I+\alpha)(J'+\gamma)-(1+\eta/Q)^2 .
 \end{aligned}                                                         \tag{13}
\]
In (9) of that calculation, write
\(V_0-\tau=d V_0+(yV_0-\tau)\) and substitute its first line.
We get
\[
 \begin{aligned}
  p d V_0&=y^{-1}(1-y^s)G_h+p(y^{s-1}-y^{1+F}),\\
  p^2Z_0&=\eta y^{s+u+I+1}P^2(T_h+X^{I-J'}C_h)\\
    &=\left(y^2+r-2+(y^{-2}-r+2)y^s\right)G_h
         -p y^s-p^2 y^{F+2}+p d^2(yV_0-\tau).
 \end{aligned}                                                         \tag{14}
\]
Here \(r=y+y^{-1}\). The last error has degree at most
\(\max(5,4+\deg\tau-n)\) by (3), and the first line gives
\[
        \deg\tau\le\max(H+\max(0,s)-2,s-1,F+1).
\]

For \(s\ge6\), the possible top degree on the last line is
\(s+H+1\), since \(F+4=H+L_0+2\le H+6\).
If \(H>0\), the sign there is \(-\eta\), impossible.
Indeed the leading sign of \(G_h\) is \(\eta\) even for \(u<2\),
by reciprocity with its unchanged low end. Thus \(H=0\),
requiring \(u=2,\ \eta=-1\) and loss two. Now \(Q\ge7\),
\(s=e+Q\ge12\) by divisibility by six,
\(\alpha=\gamma=1-1/Q\), and
\(G_h=-(1+X+\cdots+X^{Q-2})\).
In \((y^{-2}-r+2)G_h-p\) the top two terms cancel,
leaving leading term \(-X\). Therefore (14) gives
\(I=-4,\ J'=3-s\). But in (13) this yields
\[
              R/(\eta Q)\ge3s-13>(5/4)(s+1)=(5/4)A/(\eta Q),
\]
contrary to (2).

For \(s\le-6\), \(F\ge10,\ H=u\ge8\). If \(L_0\le0\),
then \(l=L_0\) and (14) has degree at most \(H+2\).
Thus \(I\le1-s,\ J'\ge0\), giving
\(A/(\eta Q)\le-5,\ R/(\eta Q)\ge-9/4\), impossible.
If \(L_0>0\), the term \(-p^2y^{F+2}\) leads, forcing
\(\eta=-1,\ I=1+L_0-s,\ J'=-l\).
For \(L_0=1\) we have \(l=1\). Divide (14) by \(-p^2 y^{F+2}\).
The term \(y^2 G_h\) gives \([X]T_h=1\), so there is at most
one positive run. But reciprocity of \(G_h\) requires
\(k_h+1-z_h=k_h-1\). Both ends being unit now forces
\(Z B_0 a^v B_0\), already reduced to a power of \(b\).
The value \(L_0=2\) is impossible by the negative leading sign
and reciprocity. For \(L_0\ge3\), the same division gives
\([X]T_h=0\), impossible for \(Q\ge2\).
This exhausts the unit cases and proves the theorem.
