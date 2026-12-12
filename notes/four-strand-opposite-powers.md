# Two large opposite end powers

**Theorem (paper proof).** Let \(a,b,c\) be the positive generators
and \(g,h\) arbitrary three-braids on \(a,b\). If the closure of
\[
                        g c^m h c^n
\]
is a knot with unit Jones polynomial, \(mn<0,\ |m|,|n|\ge2\)
and \(\max(|m|,|n|)\ge5\), it is the unknot.

The [power quotient test](four-strand-power-quotient.md) first forces
the magnitudes to be consecutive. The [twist-splitting theorem](four-strand-twist-splits.md)
covers the case where the trace does not depend on the split.
Here we rule out the other case by a reciprocal equation which no
longer contains either twist exponent. Its leading terms determine the
outside powers of both three-braid pieces. A sign from the determinant
then forces two positive shear words to be too short to give the
required traces.

## A relation independent of the twist size

Suppose we have a counterexample. Apply the power quotient test at
the larger magnitude \(k\). Writhe five is excluded even for
\(k=6\), since the smaller magnitude would have to be five, itself
an excluded order. At positive writhe one or three the smaller
magnitude must be \(k-1\); at three its signed exponent has to be
\(1\bmod k\). Thus after mirroring as needed we may take
\[
             \{m,n\}=\{k,1-k\},\quad k\ge5,\qquad K=k(k-1).
\]
Here \(w=1,3,-1\), with three-braid writhe \(e=w-1=0,2,-2\)
respectively. Put \(\epsilon=1-|e|\). With \(y=-t,\ r=y+y^{-1}\),
\(p=r-1,\ d=1-y,\ L=2-r\), use the same traces \(E,U=\tau-r\)
as in [the interpolation formula](four-strand-twist-splits.md#interpolation-and-the-two-derivatives).
Write \(\tau_*=1+r,y,y^{-1}\) in the three cases in order, and
\(W=\tau-\tau_*\).
Then \(W\ne0\) by rigidity and \(\deg_+\tau=\deg_+W\) by the
[proof of the length bound](four-strand-twist-splits.md#proof-of-the-length-consequence).
That argument for opposite signs still applies at \(k=5,6\)
since the ordinary residue for the total twist is used at both
orders, even at order four. Interpolation gives
\[
            E-LU=-\frac{L(1-y^{-1})W}{(y^m-1)(y^n-1)} .
\]

Use \(D_g,D_h\) of the [exchange proof](four-strand-exchange.md)
and write \(F_g=D_g-d,\ F=F_gF_h,\ G=y^{e+2}\bar F\).
When the braid is written \(g a^i c^m h a^j c^n\) after removing
outside powers, put
\[
 Z_0=y^{i+e_h+1}c_g\bar c_h+y^{j+e_g+1}\bar c_g c_h ,
\]
where \(c_g\) denotes the lower left polynomial and \(e_g\) the
exponent sum after removal, and similarly for \(h\).
By the calculation preceding (5) of the
[equal-sign trace proof](four-strand-equal-sign.md#relative-powers-and-the-second-equation),
\[
 d^2\tau=y^{e+2}\overline{D_gD_h}+D_gD_h-p Z_0,\qquad
                   pt(E-LU)=p^2 Z_0-r F .
\]
For the second identity subtract \(pd^2 U\) from
\(p y^{e+2}\overline{D_gD_h}-(rd-D_g)(rd-D_h)\).
Now \(y^{e+2}\bar Z_0=Z_0\), while \(pt(E-LU)\) under inversion
and multiplication by \(y^{e+2}\) becomes \(-y^2\) times itself.
It follows that
\[
 \boxed{\quad p^2 Z_0=yF+y^{-1}G,\qquad
   F-G=-\frac{p d^3 W}{(y^m-1)(y^n-1)} .\quad}                          \tag{6}
\]

We use both integral tests in the twist-splitting proof. Denote the
two integral expressions in that proof by \(A,B\), including the
outside powers in the pieces. For \(R=\tau(1)-2\) they give
\[
                R=\epsilon-KA,\qquad B=(K-1)A-\epsilon .              \tag{7}
\]
We have \(A\ne0\). Otherwise \(\tau(1)=2+\epsilon\) forces
\(\tau=\tau_*\). To see this for \(e=0\), use the
[three-braid normal form](four-strand-unitary-obstruction.md#the-other-folded-images).
An integral trace three is hyperbolic, so up to conjugacy and center
we have a cyclically alternating product in \(a,b^{-1}\). With both
letters present the trace at one is at least two plus the product
of their counts, by expanding the positive shears. Thus the product
is \(a b^{-1}\) and the writhe removes the center.
For \(e=\pm2\), trace one gives a matrix whose cube is \(-I\).
The projective quotient and writhe give the braid cube
\((ab)^{3e/2}\). The Burau matrix therefore has cube
\(-y^{3e/2}I\) and determinant \(y^e\). After dividing by \(y^{e/2}\)
the trace is one, since the cube is \(-I\) and at one the matrix
is nonscalar. This gives the asserted trace.

## Representatives and the zero case

Put \(B_0=b^{-1}\) and \(Z=(ab)^3\). For a nonzero absolute lower
left entry \(q\ge2\) at one, use the
[alternating representative](four-strand-exchange-detection.md#representatives-and-the-two-ends-of-the-polynomial)
\(Z^l W_0\) where \(W_0\) begins and ends in \(B_0\). Write \(V,J\)
for its positive and negative letter counts and \(N=V+J\).
Put \(u=3l+V,\ l_0=3l-J,\ \eta=(-1)^l\).
The intervals of \(D,c\) are \([l_0,u],[l_0+1,u]\), respectively,
with end coefficients \(\eta\). The representative writhe is
\(u+l_0\). This calculation also holds for \(q=2\), by direct use
of \(B_0^2\).

The operation \(g^*=a\,\operatorname{mirror}(g)\,a\) preserves the
representative convention. Indeed at one it replaces the two
unsigned diagonal entries by their complements in \(q\), already
in the required residue ranges. It takes
\[
        D\mapsto-y\bar D,\quad c\mapsto-y^2\bar c,\quad F_g\mapsto-y\bar F_g,
        \quad [l_0,u]\mapsto[1-u,1-l_0],\quad \eta\mapsto-\eta .
\]
For \(q=1\), take \(Z^l B_0\) for \(l\le0\), or the star of such
a word. These suffice since \(b=Za^{-2}B_0a^{-2}\) and outside
powers can be absorbed. In the first convention put
\([l_0,u]=[3l-1,3l],\ N=1,\ \eta=(-1)^l\), so
\(D=\eta y^{l_0},\ c=\eta y^u\); use the indicated transformation
for the second convention. Thus the \(D\) interval may now be
smaller, but the assertions about \(c\) and writhe remain exact.

For any of these representatives define the two changes at the ends
\[
              s=\deg_+F_g-u,\qquad t=l_0-\deg_-F_g .
\]
Both are at least \(-1\), and at most one is nonzero.
For \(q\ge2\) the high table, with coefficients divided by \(\eta\),
is
\[
\begin{array}{c|c|c}
 &s&\text{leading coefficient}\\\hline
 u\ge2&0&1\\
 u=1,\ \eta=1&0&2\\
 u=1,\ \eta=-1&-1&1+H_1\\
 u\le0&1-u&\eta
\end{array}
\]
where \(H_1\) is the normalized next coefficient of \(D\) from the
high end. This is just subtraction of \(1-y\). Use star for the
other end. For the first unit convention \(s=1-u,\ t=0\), with
high coefficient \(\eta\) and low coefficient one. Star interchanges
these rules.

Suppose now \(g\) has zero entry. Absorb its outside powers so
\(g=Z^j\), using \(j\) locally for the center. The other entry is
nonzero and \(j\) odd by \(A\ne0\). Use the representative of
\(h\) above with outside power sum \(b'\). Here \(Z_0=0\) and
\(F_g=d((-y^3)^j-1)\). Thus \(G=-y^2F\) and
\(y^{6j+1}\bar F_g=(-y^3)^j F_g\).
Comparing extremes of the remaining factor gives
\(b'=1-3j+s-t\) using the changes \(s,t\) for \(h\).
The left difference in (6) has span
\(3+3|j|+N+s+t\), where \(N\) is the length for \(h\).
But the right side has span at most \(6-2k+N+|b'|+2\).
Indeed \(\tau\) has span at most \(N+|b'|\) by counting the letters
after dropping the center, and \(\tau_*\) has span at most two with
the same reciprocal center. For the starred unit representative
one can also use \(N+|b'|+2\) for the trace bound since its
two extra outside letters give length three after dropping the center.
The resulting bound on the right is still \(6-2k+N+|b'|+2\).
As \(|s-t|\le s+t+2\), this is impossible.
The other zero entry is handled by cycling.

## Two exact outside powers

Both entries are now nonzero. Use reversal to take \(i\ge j\) and
let \(I=i+1,\ J'=j+1,\ U_0=u_g+u_h\).
Use \(S,T\) for the sums of the high and low changes of the two
pieces. Then the top degrees of \(F,G,p^2 Z_0\) are
\[
             U_0+S,\qquad U_0+I+J'+T,\qquad U_0+I+1 .
\]
The two summands in \(Z_0\) have the same leading sign.
From the formula for \(d^2\tau\),
\[
 \deg_+W\le U_0+\max(I,0)+\max(J',0)-2 .
\]
Consequently \(\deg_+(F-G)\le U_0+\max(I,0)+\max(J',0)+2-k\).
This is strictly below the larger degree of \(F,G\).
For \(I,J'\) of the same weak sign use \(S,T\ge-2\).
For \(I\ge0\ge J'\), the first equation of (6) requires at
least one degree at least \(U_0+I\). Thus the top degrees agree
with equal coefficients. The term \(yF\) then leads in (6), so
\[
                  S=I,\qquad T=-J',\qquad i-j=S+T\ge0 .              \tag{8}
\]
The products of the two normalized high coefficients and of the
two normalized low coefficients both equal \(1+[i=j]\).

Call an end affected if \(u\le1\) at the top or \(l_0\ge0\)
at the bottom, including the additive boundary case. At most one
piece has its top affected. Indeed for any such piece
\(u+l_0+s\le0\), including the unit case, so two would give
\(e\le-2\), with equality requiring both lengths minimal.
More precisely \(u+l_0+s<0\) except for the unit \(B_0\) or
the hypothetical length-two interval with \(u=1\), which cannot
occur. If both are \(B_0\), then \(S=2,\ T=0,\ i=1,\ j=-1\)
and \(e=-2\). But at one both three-braid matrices are the same
lower unit shear, and the trace shifts from \(i,j\) cancel in \(A\),
so \(A=0\). Similarly two affected bottoms force \(e\ge2\),
with equality only for the two stars of \(B_0\), again giving
\(A=0\).

Since the two twist exponents are unordered in (2) of the
[interpolation argument](four-strand-twist-splits.md#interpolation-and-the-two-derivatives), we may place
the affected top on \(g\) and affected bottom on \(h\) as follows.
If the two pieces must be interchanged, also reverse both of them
so the slot with the larger outside power remains first.
Write \(h=f^*\), and from now on compare the two words \(g,f\).
They have unaffected bottoms \(l_0\le-1\).
Their high changes are \(s=S,\ t=T\), respectively.
Use \(N,N'\) for their lengths and \(E_g,E_f\) for their
representative writhes. Thus
\[
       i=s-1,\qquad j=-t-1,\qquad
       e=E_g-E_f+s-t,\qquad \ell=i-j=s+t .                            \tag{9}
\]

### The next two coefficients

Use \(X=1/y,\ P=1-X+X^2,\ R_0=1+X^2\).
For either word, remove the central sign, shift its polynomial
to start at zero and read the coefficients of \(F_g\) from the
high and low ends as \(H'_g,E'_g\). Similarly write \(C_g,T_g\)
for the high and low lists of \(c_g\). The latter both start at
one. The high and low lists of \(D_g\) for a nonunit piece are
\(H_g,E_g^{\rm low}\) as in the
[exchange coefficient calculation](four-strand-exchange-detection.md#representatives-and-the-two-ends-of-the-polynomial).
Thus
\[
             E'_g=E_g^{\rm low}-\eta_g X^{-l_0}(1-X)
\]
for a nonunit piece, where \(\eta_g\) here denotes its central sign.
Equation (6) implies
\[
     H'_g E'_f\equiv E'_g H'_f
       \equiv \frac{P^2}{R_0}\big(C_g C_f+X^\ell T_g T_f\big)
                                                \pmod{X^{b_0}}.       \tag{10}
\]
Indeed star interchanges the two lists. The gap below the common top
in \(F-G\) is at least \(k-2+\min(I,0)-\max(J',0)\).
Since \(s,t\ge-1\) and \(s+t\ge0\), this is at least two.
Take \(b_0=2\) if either change is negative, and \(b_0=3\)
otherwise. The first equation in (6)
then gives the second congruence by \(1+X^2=R_0\).

If \(\ell=0\), both ends must have normalized coefficient two.
By the table and (9) this requires \(s=t=0\), both \(g,f\)
having \(u=1\) and positive central sign.
For \(\ell>0\), the two normalized high coefficients are both
one, since the low coefficients are one. A cancellation at one top would
require \(s=-1\) there and \(t\ge2\) at the other (or vice versa).
The canceling piece must have \(H_1=0\), hence has word
\(B_0 a^V B_0\) with \(V\ge4\), by the coefficient calculation.
The other sign must be positive. To exclude this case and use
(10) below set
\[
        a_g=[X](C_g-H'_g),\qquad b_g=[X](C_g-E'_g)
\]
when both high coefficients are one. Then
\[
                 a_g+b_f=b_g+a_f=2-[\ell=1].                         \tag{11}
\]
For the cancellation just described \(a_g=b_g=0\), since
\([X^2]H_g=1,\ [X]C_g=[X]E_g^{\rm low}=1\).
But when \(t\ge2\), a piece with positive central sign has
\(a_f>b_f\). In fact \(H'_f=1-X+O(X^2)\) and
\([X]E'_f\ge0\). Thus cancellation is impossible.

For subsequent use, a piece with \(s\ge1\) and positive central
sign has
\[
     a_g=k_g+2-[I_g=1]-[s=1],\qquad b_g=1-[I_g=1]                     \tag{12}
\]
if it is mixed. Here \(k_g\) counts positive runs and \(I_g,L_g\)
are the first and last negative lengths. Indeed
\(H'_g=1-X+X^s H_g\) and \([X]C_g=k_g+1-[I_g=1]\).
For a pure piece \(Z^l B_0^q\) the same formulas apply with
\(k_g=0\) and no indicated unit end, including \(B_0\) itself
where \(C_g=1,\ F_g=y^{-1}-1+y\). For \(q=1,\ l<0\), one has
\(a_g=1,\ b_g=0\) instead.

## Integral estimates

Write the matrices at one as
\[
        \eta\begin{pmatrix}a&b\\ q&d_0\end{pmatrix},\qquad
        \nu\begin{pmatrix}a'&b'\\ Q&d'\end{pmatrix}
\]
for \(g,f\), with \(\eta,\nu\) the central signs.
In particular \(q\ge N,\ Q\ge N'\). Use
\[
 \alpha=a/q,\quad \gamma=d_0/q,\quad
 \alpha'=a'/Q,\quad \gamma'=d'/Q,\qquad
 \theta=\alpha+\gamma-2\eta/q,\quad
 \theta'=\alpha'+\gamma'-2\nu/Q .
\]
All four ratios lie in \((0,1]\).
We occasionally exchange the labels of \(g,f\) in the estimates
only. Write \(\xi=1\) in the original order, \(-1\) after this
exchange, and \(e'=\xi e\). Read (9) with \(e'\) on the left.
Then with \(\Delta=\eta/q-\nu/Q\), direct multiplication gives
\[
\begin{aligned}
 u_*&=s-t+\theta-\theta'=\xi A/(\eta\nu qQ),\\
 R/(\eta\nu qQ)&=-(\alpha-\gamma'-t)(\gamma-\alpha'+s)+\Delta^2,\\
 B/(\eta\nu qQ)&=1+\eta(E_g+s-t-\theta')/q
                         +\nu(E_f-s+t-\theta)/Q .                    \tag{13}
\end{aligned}
\]
For example \(h=f^*\) has sign \(-\nu\), with diagonal ratios
\(1-\alpha',1-\gamma'\). This also holds for a starred unit.
The last two right sides are symmetric under exchanging the labels.
The sum of the two factors in the middle line is \(u_*+2\Delta\).
Thus the arithmetic mean inequality gives
\[
            R/(\eta\nu qQ)\ge-u_*^2/4-u_*\Delta .
\]
Whenever \(|u_*|\le10\) we must have
\[
                  A/(\eta\nu)<0,\qquad B/(\eta\nu)\le 2-K .            \tag{14}
\]
Indeed for \(A/(\eta\nu)>0\), (7) would require
\(K\le1/|A|+|u_*|/4+|\Delta|<20\). Recall \(A\ne0\).

For a mixed positive shear word with counts \(V,J\) we repeatedly use
\[
      q\ge 2N-3+(V-1)(J-3)+[k_g\ge2](V-1)(J-2) .                      \tag{15}
\]
See the [shear bound](four-strand-equal-sign-exterior.md#a-bound-on-the-missed-distance).
For a single positive run with outer lengths \(I,L'\),
\(q=I+L'+V I L'\). For positive central sign its
\(\theta=V(I+L')/q\). In general, for nonunit pieces
\(0\le\theta\le2\), and in a mixed word
\(\alpha<1/I,\ \gamma<1/L'\) by removing the end runs.

## Equal outside powers

In this case \(s=t=0,\ \eta=\nu=1,\ u_g=u_f=1\).
Thus the two positive counts are \(1\bmod6\), and
\(N'=N+e'\). Let \(z_g,z_f\) count the end runs of length one.
Take the linear terms in (10), using \([X]H'_g=k_g-z_g\) and
\([X]E'_g=k_g\). The right side has linear coefficient
\(2k_g+2k_f-z_g-z_f\), so
\[
                            k_g=z_f,\qquad k_f=z_g .
\]
From (7) and (13),
\[
       K|\theta-\theta'|\le 1+1/9+1/9,\qquad
       B=qQ-(N-2+\theta')Q-(N'-2+\theta)q\le 2-K .                    \tag{16}
\]
Here \(q,Q\ge3\) and we used (14).

If the run counts differ, the piece with one positive run has
both end lengths one. Its positive count cannot be one since the
other length is at least ten. Thus its normalized trace is at least
\(2-4/9\), whereas the other is below \(3/2\). This contradicts
(16), using \(1+2/81\) in place of \(1+2/9\) since here
\(q,Q\ge9\).
If each has a single positive run, then each has exactly one unit
end. A single positive letter gives normalized trace at most
\(3/5\), and at least seven give more than \(7/8\).
If both have a single letter, then \(q=2N-3,\ \theta=(q+1)/(2q)\)
and similarly for \(f\), giving \(B=-1\).

In all remaining cases \(q\ge2N+3\) by (15), except that a single
positive run with negative lengths 1 and 2 gives \(q=2N-3\).
The same holds for \(f\). If neither is exceptional, \(B>0\)
in (16). If both are exceptional, \(N'-N\) is a multiple of six
and has absolute value at most two, so the lengths, hence normalized
traces, agree. This gives \(A=0\). Finally if just \(g\) is
exceptional, \(\theta<3/2,\ \theta'\le2\). Thus
\[
       B\ge (N-3)Q-(N'-1/2)(2N-3)
           \ge (N-3)(2N'+3)-(N'-1/2)(2N-3)>-10 ,
\]
using \(N\ge10,\ N'\le N+2\). This contradicts (16).

## One extended top

Let \(\ell>0\). After exchanging the labels if necessary,
suppose \(s\ge1,\ t=0\). The table requires \(\eta=1\) and
\(f\) regular, meaning \(u_f\ge2\) and its low degree at most
\(-1\). In particular \(Q\ge3\).
By (7) and (13),
\[
                 K|s+\theta-\theta'|\le s+4 .
\]
Indeed \(|\alpha-\gamma'|\le1,\ \Delta^2\le(1+1/3)^2\).
Since \(0\le\theta'\le2\), we have \(s\le2\).
At \(s=2\), \(u_g=-1\) requires a mixed word with \(V\ge5\).
For this case (11) gives more information. In fact \(E_g=-2-N\),
so \(E_f=E_g+2-e'\le2-N\) and the minimum degree for \(f\)
is at most \(-2\). Thus \(b_f=1-[I_f=1]\) by the ordinary
linear coefficient calculation, with indicator zero for a pure
power. Equations (11)–(12) give \(k_g+1=[I_g=1]+[I_f=1]\).
Hence \(g\) has just one positive run and begins with a single
negative letter. This gives \(\theta\ge5/6\), impossible.
We conclude \(s=1,\ E_g=-N,\ E_f=1-N-e'\).

### Pure first piece

Let \(g=B_0^N\), so \(q=N,\ \theta=0\). Put
\(b_1=Q(\theta'-1)\in\mathbb Z\).
We have \(A=-\xi\nu N b_1,\ B=-\nu b_1-N(N+e')\) by (13).
Consequently
\[
            (\xi(K-1)N-1)b_1=\nu(N(N+e')-\epsilon).
\]
Since \(b_1\ne0\), we have \(N\ge3\) and
\[
      |b_1|\le\frac{(N+1)^2}{19N-1}<N/2,\qquad
      b_1\equiv\nu\epsilon\pmod N .
\]
Thus \(b_1=\nu\epsilon\), and \(\xi(K-1)=\epsilon(N+e')\),
so \(\xi=\epsilon\).

Write \(F_0=Q-a'\) and \(H_0=(F_0 d'+1)/Q\), a positive integer
by the determinant. Now \(d'-F_0=2\nu+b_1\). Expanding the second
line of (13) with \(\alpha=\gamma=1/N\) gives
\[
                   R=\nu b_1+\nu N H_0 .
\]
By (7), \(H_0=K\xi b_1\), even. But \(d'-F_0\) is odd,
so \(F_0d'+1\) is odd, impossible.

### Mixed first piece

Here \(V\ge6\) is divisible by six. Since \(E_f=1-N-e'\)
the low coefficient of \(f\) is unaffected through order two.
As for \(s=2\), (11)–(12) give \(k_g=1,\ I_g=I_f=1\).
Thus \(\theta\ge6/7\). Here \(q\ge8,\ Q\ge3\), so the bound for
\(K|1+\theta-\theta'|\) improves to \(2+(1/8+1/3)^2+1/24<5/2\).
Hence
\[
             \theta'>1+6/7-1/8>1.7,\qquad
                 \theta<1+1/8 .
\]
In particular \(L_g\ge3\), since \(L_g=1,2\) give
\(\theta\ge6/5\). Equation (14) requires
\[
                (N-1+\theta')/q+\nu(N+e'+\theta)/Q>1 .                \tag{17}
\]
The first term is at most
\((V+L_g+2)/((V+1)L_g+1)\le1/2\), so \(\nu=1\).
Thus \(L_f=1\) since otherwise \(\theta'<3/2\).
Also \(a_f=1\) by (11), whence \(u_f\ne2\):
at \(u_f=2\) the subtraction of \(1-y\) would give \(a_f=2\).

Now \(N'=2u_f+N+e'-1\ge N+e'+5\).
If the negative count in \(f\) is at least three, (15) gives
\(Q\ge2N'-3\), violating (17). Otherwise \(f\) has word
\(B_0 a^{V'} B_0\) before the center. In particular \(V'\ge2\).
The quadratic coefficients of the first two products in (10)
are respectively 2 and \(3+[u_f=3]\).
Indeed for \(g\) the high and low lists start with
\((1,0,1),(1,1,2)\); for \(f\) they start with
\((1,0,1+[u_f=3]),(1,1,1)\) by the single-run formulas.
This contradicts (10).

## Two extended tops

Now \(s,t\ge1\) and \(\eta=\nu\) by the leading signs.
The two factors in (13) have opposite signs, with magnitudes
at least \(\gamma'\ge1/Q\) and \(\gamma\ge1/q\), respectively.
Thus \(R\ge1,\ A<0\) by (7) and \(A\ne0\), and
\(B\le2-K\) by (7). With \(E_g=2-2s-N,\ E_f=2-2t-N'\)
the last identity of (13) reads
\[
       \frac{B}{qQ}
         =1-\eta\left(\frac{N+s+t-2+\theta'}q+
                       \frac{N'+s+t-2+\theta}Q\right).                 \tag{18}
\]
Hence \(\eta=\nu=1\). Both normalized traces are in \([0,2]\).
By (7) and (18),
\[
\begin{aligned}
  |u_*|&\le \frac{1+(s+t)(1/q+1/Q)+1/(qQ)}{19},\\
  (s-1)(t-1)&<R/(qQ)
      \le \frac{20}{19}\big(1+(s+t)(1/q+1/Q)\big)+\frac1{19qQ}.
                                                                         \tag{19}
\end{aligned}
\]
The second upper bound follows from \((K-1)R=-KB-\epsilon\).

First \(s,t\le4\). To check this take \(s\ge t\).
If \(s\ge7\), then \(t\ge4\) by
\(s-t\le2+(2+4s)/19\). At \(t=4\), \(f\) is mixed with
\(Q\ge5\), so \(1/q+1/Q\le6/5\) and (19) fails for \(s\ge7\).
For \(t\ge5\), if either \(q\) or \(Q\) is at least two,
\(1/q+1/Q\le3/2\), so the second inequality of (19) fails
already at \(7,5\) and increasingly thereafter. For two unit
entries the middle expression is \(st\), also too large.
If \(s=5,6\), the first bound of (19) initially gives \(t\ge2\).
Both pieces are mixed since
a pure piece requires distance \(1\bmod6\).
Their positive counts are at least \(7-s,7-t\), respectively.
Thus \(q,Q\ge3\), and the first bound now gives \(t\ge3\).
The second inequality of (19) fails
already at \(5,3\).

For distances at most four, the only pure possibility is at
distance one. Let \(b\) count how many of the two pieces are
mixed with a single initial \(B_0\). Equations (11)–(12) give
\[
              k_g=b-1+[s=1],\qquad k_f=b-1+[t=1] .                   \tag{20}
\]
If \(b=0\), both pieces are pure of distance one and \(A=0\).
If \(b=1\), both distances must be one since a pure piece
cannot have distance greater than one.

### At least one distance greater than one

Here \(b=2\). Each piece with distance greater than one has a
single positive run with \(V\ge7-s\) or \(V'\ge7-t\).
If both distances exceed one, then \(q\ge9-s,\ Q\ge9-t\).
Use \(I_g=I_f=1\) and write \(j,j'\) for the final lengths.
In particular \(d_0=V+1,\ d'=V'+1\).
Equations (7), (13) and (18) imply
\[
\begin{split}
 (s-1)(t-1)+d_0/q+d'/Q
 &<R/(qQ)\\
 &=-B/(qQ)-A/(qQ)\\
 &\le -1+(d_0+j+s+t-2+\theta')/q\\
 &\hspace{35mm} +(d'+j'+s+t-2+\theta)/Q+|u_*| .
\end{split}
\]
As \(q=(V+1)j+1\), the remaining fraction
\((j+s+t-2+\theta')/q\) is at most \((s+t+1)/(9-s)\),
and likewise for \(f\). This would require
\[
          1+(s-1)(t-1)<(s+t+1)(1/(9-s)+1/(9-t))+1/4 ,
\]
using (19) for \(|u_*|\). This fails for \(2\le s,t\le4\).

Otherwise put \(s=1,\ 2\le t\le4\). Then \(k_g=2,\ k_f=1\),
\(q\ge20\) by (15), \(Q\ge5\), and (19) gives \(|u_*|<1/8\).
Since \(\theta'\ge3/4\) and \(\theta<2\), we have \(t=2\),
so \(V'\ge5,\ Q\ge7\) and (19) gives \(|u_*|<1/10\).
Thus \(\theta'\ge5/6,\ \theta>1.7,\ \theta'<1.1\).
Hence \(L_g=1,\ L_f\ge3\).
Write the word of \(g\) as \(B_0 a^{v_1}B_0^j a^{v_2}B_0\).
Multiplication gives \(2-\theta=(j(V+2)+4)/q\).
Thus
\[
           (N+1+\theta')/q\le2-\theta<0.3,\qquad
           (N'+1+\theta)/Q
             \le\frac{V'+L_f+4}{(V'+1)L_f+1}\le12/19 .
\]
This violates (18) with \(B<0\).

### Two distances one

Here \(N'=N+e'\) and \(V,V'\) are positive multiples of six.
If \(b=2\), each piece has two positive runs. By (15),
\(q\ge2VJ-3V+2\), and similarly for \(Q\).
Thus
\[
             (N+\theta')/q\le (V+J+2)/(2VJ-3V+2)\le11/20.
\]
At \(J\ge4\) this improves to \(12/32\), so (18) requires
\(J=J'=3\), writing \(J'\) here for the second negative count.
Then both final lengths are one, so
\(\gamma,\gamma'>1/2\), giving \(R/(qQ)>1/4\) by (13).
But \(-B/(qQ)\le1/10\) and \(|A|/(qQ)<1/10\) by (19),
inconsistent with \(R=-A-B\).

Finally \(b=1\) gives one positive run in each, with
\(I_g=1,\ I_f\ge2\) after relabeling.
The quadratic coefficient of (10) forces \(I_f=2\).
Indeed the coefficient in \(H'_g E'_f\) is
\(2+[L_g\ge2]+[L_f\ge2]\) by the single-run formulas.
For \(C\) the quadratic coefficient for any single positive
run of length at least two is
\[
             1+[L\ge2]+[I\ge2]+[I\ge3]
\]
by expanding the lower left entry as in
[the exchange proof](four-strand-exchange-detection.md#representatives-and-the-two-ends-of-the-polynomial).
Thus on the right of (10), with \(P^2/R_0\equiv1-2X+2X^2\)
and \(\ell=2\), the same coefficient has the extra term
\([I_f\ge3]\).

We have \(|\theta-\theta'|<1/10\) by (19) as \(q,Q\ge8\).
If \(L_f\ge2\), then \(\theta'<1\), so \(L_g\ge3\).
Now
\[
  \frac{N+\theta'}q\le
      \frac{V+L_g+2}{(V+1)L_g+1}\le\frac12,\qquad
  \frac{N'+\theta}Q\le
      \frac{V'+L_f+4}{2V'L_f+L_f+2}\le\frac{12}{28}.
\]
This violates (18). Hence \(L_f=1\).
Since \(V'+3=V+L_g+1+e'\), the length \(L_g\) is even.
If \(L_g\ge4\) then \(V'\ge V\), giving
\[
       \theta'-\theta\ge
             \frac{3V}{2V+3}-\frac{5V}{4V+5}>\frac1{10}
                         \qquad(V\ge6).
\]
Thus \(L_g=2\). But then \(V'=V+e'\) forces \(V'=V\);
the two normalized traces agree and \(A=0\). This last
contradiction proves the theorem.
