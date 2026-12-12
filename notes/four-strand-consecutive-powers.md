# Two large end powers of the same sign

**Theorem (paper proof with a short divisor check).** Let \(a,b,c\)
be the standard positive generators of the four-strand braid group.
Suppose \(g,h\) are arbitrary three-braids on \(a,b\), and
\(m,n\) have the same sign, with
\(\min(|m|,|n|)\ge2,\ \max(|m|,|n|)\ge6\).
If \(g c^m h c^n\) closes to a knot, its Jones polynomial
is different from one.

The [power quotient test](four-strand-power-quotient.md) at both
orders reduces the problem, after mirroring and cycling, to the
positive consecutive powers below with writhe \(1\) or \(-1\).
Indeed writhe five in absolute value is impossible even at order
six, since the other order would have to be five. At positive
writhe three the signed residue must be one in both directions
at orders \(k,k-1\) for \(k\ge6\), impossible with the same sign.
At writhe one the two magnitudes must be consecutive.

The main idea is to read the sign of a three-braid trace at one
and compare it with the sign at infinity. The comparison forces
the two polynomials from the exchange formula into three rows
of possible degrees and outside powers in (12). The rest of the
proof uses two more coefficients and the sizes of positive shear
matrices. The only finite check, in (10) and (15), runs with
`python3 scripts/four-strand-consecutive-powers.py`.

The [Lean interpolation](../Proofs/FourStrandEndPowers.lean) works
without division. The [Lean arithmetic](../Proofs/FourStrandEndObstruction.lean)
checks (2) as `unitJones_consecutive` and the integer inequality
behind (4) as `unitJones_sign_bound`. The endpoint and shear arguments
in the theorem are paper proofs.

## Setup and two initial exclusions

Consider a four-braid
\[
                        g c^k h c^{k-1},\qquad k\ge5 ,
\]
where \(g,h\) are arbitrary three-braids on \(a,b\). Assume the writhe
\(w\) is \(1\) or \(-1\). These are the only surviving writhes
for two positive end powers \(k,k-1\) once \(k\ge6\), by the
[power quotient test](four-strand-power-quotient.md) at both orders.

The first part works also at \(k=5\) for these two writhes.
The Jones polynomial of
a knot in this class cannot be one if

* either lower left entry in the integral three-braid matrices vanishes, or
* both diagonal polynomials \(D_g,D_h\) have minimum degree at most
  \(-1\) and maximum degree at least three.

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
                 G=(1+y^{c_0})N_0+(1+y^{-c_0})y^e d^2
\]
has degree \(H-1+c_0\ge H+2\). But \(\deg F\le H+1\)
and \(\deg(pd^2(\tau-1))\le H+2\). By the second comparison
in (1), we must have \(c_0=3\). This forces \(M=9,w=-1,\mu=1\).
In that case \(D_h\) is a monomial of degree \(l_h\), say.
Since \(P=e+3-c_0-l_h\) and \(P=H\ge5\), we have \(l_h<0\).
Then \(\deg F=c_0+2\), while \(H=c_0+3\), so the third
comparison cannot cancel the term of degree \(H+2\) in \(G\).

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
Equivalently, writing \(\lambda,\mu\) for the signed entries
(negated lower left entries), \(\lambda\mu=\delta Q\).
In the case \(x>0\) the Lean bound says
\[
       4(D-1)A\lambda\mu\le MA(A+4(\lambda+\mu)).
\]
Dividing by \(4MA\lambda\mu>0\) gives the same contradiction
since \((\lambda+\mu)/(\lambda\mu)=-\Delta\).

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

## Bounding the other end

For \(k\ge6\) we can remove the condition on the low degrees
from the argument for \(P=H\). In fact
\[
  \boxed{\quad L_0:=\sum(\deg_-D_g-\deg_-(D_g-d))\le2,\qquad P=H .\quad}     \tag{5}
\]
In particular **each** polynomial starts at degree at most two.
For this last assertion, once \(P=H\) we have
\(\sum(\deg(rd-D_g)+\deg_-D_g)=e+3<0\), so at least one piece
has negative lowest degree and contributes zero to \(L_0\).
A lowest degree greater than two on the other would violate (5).

Here are details. In the rest of the proof use \(a_g\) for the
degree change denoted by \(s\) in (4), reserving \(s,t\) for
\(i+1,-j-1\). Take \(i\ge j\) by reversal. Then
\[
 \deg(p^2 Z_0)=u_g+u_h+s+1,\qquad
          P=u_g+u_h+s-t+1-\sum\chi .
\]
This follows from the endpoints of the lower left polynomials, as
in [the outside-power calculation](four-strand-opposite-powers.md#two-exact-outside-powers).
Both summands in \(Z_0\) have leading sign \(\delta\). We may
interchange the pieces by also reversing them to keep \(i\ge j\).
The order of the two end powers is immaterial in interpolation.

### Large displacement

Suppose \(L_0\ge4\). Then \(G\) alone leads on the right in the
third comparison of (1). Indeed if \(H=P\), then
\(\deg G=H-1+L_0\ge H+3\), while \(\deg(pF)\le H+3\),
with equality only when both \(\deg D\)'s are two. That exception
is impossible since at least one lowest degree is negative and
the other could contribute at most two to \(L_0\).
If \(H\ne P\), the first comparison forces
\(b\ge\max(H,P)+k-1\), so \(b=\deg G\) since
\(\deg F\le H+2\). In either case
\[
     t=L_0-1-\sum\chi,\qquad
     s\ge a_g+a_h+\min(L_0-2,k-2)\ge0 .
\]
Now \(e=\sum(u+\deg_-(D_g-d))+s-1\).
Consequently one piece, say \(g\), has \(\deg_-D_g<0\).
The other, \(h=f^*\), has lowest degree \(L_0\) and its
representative interval starts at \(t+1\). Here star is the
[normalized mirror](four-strand-opposite-powers.md#representatives-and-the-zero-case).
Thus \(u_f=-t,\ t\ge3\), as a starred unit with lowest degree
at least four starts at \(3j+2\) for \(j\ge1\) (its actual
monomial degree). The central sign of \(f\) is positive, since
\(G\) has leading sign \(\delta\) while \(D_h-d\) starts with
coefficient \(-1\). Also \(a_h=0\). Writing \(m=\min(t,k-1)\)
gives
\[
                    s\ge m-2,\qquad u_g\ge m-s                        \tag{6}
\]
by \(a_g\ge-1,\ u_g+a_g\ge1\).

For local estimates write \(q,Q\) for the absolute entries of
\(g,f\), \(N,N'\) for their lengths and \(\eta,1\) for their
central signs. Use primes on the diagonal ratios for \(f\), and set
\[
 \theta=\alpha+\gamma-2\eta/q,\quad
 \theta'=\alpha'+\gamma'-2/Q,\quad
 v=s-t+\theta-\theta',\qquad \Delta_0=\eta/q-1/Q .
\]
Thus \(\theta,\theta'\in[0,2]\) except for \(\theta=4\)
when \(q=1,\eta=-1\). By
[the integral multiplication (13)](four-strand-opposite-powers.md#integral-estimates)
with \(E=2u_g-N,\ E'=-2t-N'\),
\[
\begin{aligned}
 A/(\eta qQ)&=v,\\
 R/(\eta qQ)&=(t-\alpha+\gamma')(s-\alpha'+\gamma)+\Delta_0^2,\\
 B/(\eta qQ)&=1+\eta(E+s-t-\theta')/q+(E'-s+t-\theta)/Q .
\end{aligned}                                                         \tag{7}
\]
In particular \(v>0\) by (2), since \(s,t\ge1\).

We give an elementary size bound for (7).
From \(R+B=-4-z\) we have
\[
                (R+B)/(\eta qQ)=-v/M-(4-4w/M)/(\eta qQ).
\]
In the middle line of (7) the two factors are at least
\(t-1+1/Q,\ s-1+1/q\). For the last line use
\[
 -\eta(E+s-t-\theta')\le
 N+\max(s+t+2-2m,s-t-2)
\]
by (6) for the positive sign, and \(E\le N-2\) for the
negative sign. Using \(N\le q,\ N'\le Q\) we obtain
\[
 (s-1)(t-1)
   <1+\frac{s+3-2m}{q}+\frac{t+1+\theta}{Q}
                              +\frac{7}{2qQ}.                         \tag{8}
\]
For \(\eta=1\) we may drop the last fraction altogether.

* If \(t\ge5\) and \(s\ge5\), the right side is at most
  \(1+\max(0,s-7)+t+5+7/2\), already too small at \(5,5\)
  and increasingly so thereafter. If \(s\le4\), then
  \(u_g\ge1\) by (6), so \(q\ge2,\ \theta\le2\).
  Since \(v>0\), only \(s=4,t=5\) can occur, impossible
  in (8) even with \(Q=1\).
* At \(t=4\), \(f\) is mixed with positive letter count
  \(V'\ge2\) since \(u_f=-4\) and its sign is positive.
  Thus \(Q\ge4\). If \(s=2\) then \(q\ge2\) and \(v\le0\).
  For \(s\ge3\), the right side is at most
  \(1+\max(0,s-5)+9/4+7/8<3(s-1)\).
* At \(t=3\) we have \(V'\ge3,\ Q\ge5\).
  Again \(s=1\) would give \(v\le0\).
  For \(s\ge3\), (8) fails since
  \(1+s-3+8/5+7/10<2(s-1)\).
  If \(s=2\), then \(u_g\ge1\) and \(\theta'<1\).
  Thus \(Q\ge7\), since a single run flanked by two single
  letters would have \(\theta'=2V'/(V'+2)>1\), and at
  least three negative letters give \(Q\ge3+2V'\) by
  [the shear bound](four-strand-exchange-detection.md#representatives-and-the-two-ends-of-the-polynomial).
  Now the right side of (8) is at most \(1+6/7\).

### Displacement three

It remains to exclude \(L_0=3\). Now \(P=H\) by (1).
Again \(g\) has negative lowest degree and \(h=f^*\) has lowest
degree three. Such an \(h\) cannot be a unit, so \(u_f=-2\),
\(u_h\ge5\), and both changes \(\chi\) vanish.
We have \(s-t=a_g-1\). If \(u_g=2\), matching leading
coefficients of \(pN_0,J\) requires a cancellation on \(g\)
with next coefficient of absolute value one. As in the
[exchange argument](four-strand-exchange-detection.md#matching-degrees-for-the-remaining-inputs),
this gives \(a_g=-1,\ \theta=2\) from \(B_0 a^V B_0\) with
negative central sign. But (4) requires
\(s-t+\theta-\theta'>0\), impossible since \(\theta'\ge0\)
even with negative sign on \(f\) (use that sign in \(\theta'\)).

Otherwise \(\deg(pF)\le H+1\), so \(G\) of degree \(H+2\)
again leads. Thus \(t=2,\ s=1+a_g\), the sign on \(f\)
is positive, and (7) holds. We have \(V'\ge4,\ Q\ge6\),
and \(Q\gamma'\ge V'+1\ge5\) by shear multiplication.

If \(u_g\le1\), the leading comparison of \(J,pN_0\) gives
\(\eta=1,\ u_g=3-s\). For \(s\ge3\) use the positive-sign
estimate in (8) with \(m=3\), valid here by \(u_g=3-s\).
It would require \(s-1<1+(s-3)/q+5/6\).
For \(s=2\), the second line of (7) is at least
\(1+\gamma'+1-\alpha'\ge1+6/Q\).
The last line is at least \(-1-6/Q\) since \(E=2-N\).
This contradicts \(R+B<0\) by (2) and \(v>0\).

Finally \(u_g\ge3\) gives \(s=1\). Since \(v>0\), the second
factor in (7) exceeds the first plus \(2\Delta_0\).
Consequently
\[
        R/(\eta qQ)>(2-\alpha+\gamma'+\Delta_0)^2
                  \ge (1+4/Q)^2 .
\]
Here \(\alpha-\eta/q\le1\) since \(q\ge2\).
Also \(-\eta(E-1-\theta')\le N-3\) by \(6-N\le E\le N-2\).
So \(B/(\eta qQ)\ge -1+3/q-5/Q\). The sum exceeds
\( (4+4/M)/(qQ)\), impossible. This proves (5).

## At least one low upper endpoint

We continue with \(k\ge6\). We will show that **exactly one**
piece has \(\deg D\le1\), and the other has \(\deg D\ge3\).
In particular neither piece can have upper degree two.

First both upper degrees cannot be at most two. To see this,
record the difference between the linear coefficient of \(D\)
read from the bottom and that of \(rd-D\) read from the top,
each divided by its own endpoint coefficient. The two differences
sum to one, by the first comparison in (1). Indeed \(P=H\),
\(\deg G\le H+1,\ b\le H+2\), so the error is at least three
steps down, and \(p\) contributes \(-1\) at the next step.

For a piece with \(u\le0\) the difference is at least one.
The low coefficient of \(D\) is nonnegative, and \(rd-D\)
starts from the top with coefficients \(-1,1\).
At \(u=1\) the piece is mixed, with low coefficient at least one,
and the next normalized coefficient of \(rd-D\) is zero or
\(-2\). At \(u=2\), matching leading coefficients requires
negative sign and cancellation with next coefficient one.
For a nonunit piece this gives \(B_0 a^V B_0\) before the center,
with \(V\equiv5\bmod6\), by the
[exchange coefficient calculation](four-strand-exchange-detection.md#representatives-and-the-two-ends-of-the-polynomial).
The high coefficients of \(D\) are \(-1,0,-1\), so the next
coefficient of \(rd-D\) vanishes while the low linear coefficient
of \(D\) is one. For the starred unit \(D=-y^2\), we have
\(rd-D=p\), giving the same difference one. These cases are
exhaustive by (5) and the unit conventions.

If one upper degree is two and the other at least three,
the degree-two piece must be the starred unit. Otherwise
\(i+j=-4\) by \(P=H\), whereas
\(\sum(\alpha+\gamma-2\eta/q)\le4\), contradicting \(x<0\)
in (3)–(4). Here a starred unit with higher degree is excluded
by (5).

### Reduction for two high endpoints

We handle the starred unit together with the case of two
upper degrees at least three. In the latter case both \(\chi\)
vanish and \(s-t=-1\). Choose \(g\) with negative lowest degree.
We have \(\deg F=H\), with leading sign \(\delta\).
Thus \(\deg G\ge H\) and its leading sign must be \(\delta\),
by (1) and (4). In particular \(h=f^*\) has lowest degree one or
two, and \(f\) has positive central sign.
At lowest degree two the terms \(pF,G\) both lead with
coefficient \(\delta\) in degree \(H+1\), requiring \(i=j\)
in \(Z_0\), impossible since \(s-t=-1\).
At lowest degree one \(pF\) alone leads, giving \(s=0,t=1\).
In the starred unit case choose \(h\) to be the starred unit.
Then \(s-t=-1,\ \deg F=\deg G=H+1\), so \(pF\) again
leads and gives \(s=0,t=1\).

We are left with \(u_g\ge3,\ u_f=0,\ s=0,\ t=1\) in both cases.
In the notation of (7),
\[
        E=e+1-N',\qquad N=N'+2u_g-1-e,\qquad
                   v=\theta-1-\theta'>0 .                              \tag{9}
\]
In particular \(\theta'<1\).

### Pure \(f\)

Here \(f=B_0^Q\), allowing \(Q=1\). Write \(a,b_0,q,d_0\)
for the unsigned entries of \(g\) at one, in row order, and put
\(b_1=qv=a+d_0-q-2\eta>0\). Formula (7) gives
\[
 A=\eta Qb_1,\qquad R=\eta(Q(d_0-b_0)+b_1),\qquad
                         B=Q(e-Q)-\eta b_1 .
\]
Thus \(Q\mid4(M-w)\), since \(Q\mid R+B=-4-z\)
and \(Q\mid4w+Mz\). Also \(M\eta b_1\equiv w\bmod Q\).
Substitution in the last equation of (2) gives
\[
                \eta b_1=4+\frac{(Q-w)(MQ-3)}{(D+1)Q-M} .              \tag{10}
\]
Hence \(\eta=1\). For \(Q\ge2\) the positive fraction
\(b_1-4\) is less than \(4(Q+1)/(M-2)\).
Since \(Q\mid4(b_1-1)\) by the two congruences, we have
\(Q<12+16(Q+1)/(M-2)\). For \(M\ge101\) this gives \(Q\le14\),
making the fraction smaller than one. The
[short integer check](../scripts/four-strand-consecutive-powers.py)
excludes all 975 divisor cases with \(11\le M<101,\ Q\ge2\).

For \(Q=1\) the fraction in (10) is zero at \(w=1\), and
\(8/(M-1)\) at \(w=-1\). Thus \(w=1,\ b_1=4,\ z=0\).
Here \(D_h=-y^2,\ rd-D_h=p\), so (1)'s exact trace identities give
\[
 \frac{E_{\rm exch}}{L}
      =\frac{D_g-y^e\bar D_g-rd}{d^2}
      =\frac{\tau_x-r}{d},
          \qquad x=g a^{-1}.
\]
We write \(E_{\rm exch}\) for the exchange trace to distinguish it
from the representative writhe \(E\). The second equality uses
[diagonal reciprocity](four-strand-exchange.md#a-reciprocal-equation)
and \(e_x=e-1\). But \(\tau_x(1)=6\) and \(\tau(1)=M+2\).
A three-braid with integral trace \(n>2\) has trace span at most
\(n-1\). Indeed in cyclic shear form with both counts positive,
their sum is at most one plus their product, which is at most
\(n-2\). Thus \(\deg\tau_x\le(e+4)/2<0\) and
\(\deg\tau\le(e+M+1)/2=1\), by reciprocity.
The term \(\Pi E_{\rm exch}/L\) has degree \(M\), too high for
\(T-Y(\tau-r)\). This excludes the unit as well.

### Mixed \(f\)

The positive count \(V'\) is a positive multiple of six.
We have \(Q\ge2N'+2\). Indeed if there are at least four
negative letters, the [shear bound (15)](four-strand-opposite-powers.md#integral-estimates)
gives \(Q\ge2N'-3+(V'-1)\). With three negative letters and two
positive runs the same bound \(Q\ge2N'+2\) holds. A single
positive run with only two or three negative letters has
\(\theta'\ge1\).
Equations (2) and (7) now give
\[
  1+\eta(E-1-\theta')/q-(N'-1+\theta)/Q=B/(\eta qQ)<0 .
\]
In fact \(A\) has sign \(\eta\), and \(B\) has sign opposite
to \(A\) in (2). The last fraction is at most \(1/2\).
Thus \(\eta=1,\ q<2(N-2u_g+1+\theta')<2N-8\).
Since \(\theta>1\), the piece \(g\) is mixed, so the shear
bound forces just two negative letters. Hence \(g\) is
\(B_0 a^V B_0\) before its center, with \(V=N-2\).

For clarity, read coefficients in \(X=1/y\).
Use \(H_g,E_g,C_g,T_g\) as in
[the four-coefficient calculation](four-strand-equal-sign.md#the-four-coefficients)
for the high and low lists of \(D_g\) and the lower left polynomial.
In this paragraph \(E_g\) denotes a list. Set
\(P_0=1-X+X^2,\ R_0=1+X^2\). Then (1) gives modulo \(X^4\)
\[
\begin{aligned}
 P_0 E_g H_f &\equiv
      (H_g+X^{u_g-2}(1-X)R_0) E_f,\\
 P_0^2(C_g C_f+X T_g T_f)&\equiv
      P_0 (H_g+X^{u_g-1}(1-X)) E_f
               +X E_g(1-X+X H_f).
\end{aligned}                                                          \tag{11}
\]
Indeed \(u_h=N'+1\), \(\deg_-D_g=u_g-N\), and the low
corrections on \(g,f\) are beyond this precision. The constant
term \(p^2d^2\) in the third comparison of (1) is also too low.
For \(g\) we have
\[
             C_g=T_g=E_g\equiv(1-X)^{-1},\qquad H_g\equiv P_0 E_g
                                                    \pmod{X^4}.
\]
These follow by multiplying the two shears, since \(V>4\).

Let \(k_f\) count positive runs and \(z_f\) the number of
unit negative end runs in \(f\). The linear terms of (11) give
\(1-z_f=[u_g=3]\) and \([X]C_f=[X]E_f\).
The second requires a unit initial negative run, by the
[coefficient formulas](four-strand-exchange-detection.md#representatives-and-the-two-ends-of-the-polynomial).
Thus \(u_g\ge4,\ z_f=1\). Through order two, the second comparison
now reads
\[
               P_0^2(C_f-E_f+X T_f)\equiv X(1-X+XH_f)\pmod{X^3}.
\]
Here \([X]T_f=k_f+1\), and
\(C_f-E_f=X^{v_1+1}(1+O(X))\) for initial positive length
\(v_1\), by (10) of the exchange coefficient calculation.
Thus \(k_f+[v_1=1]=1\). The single run has length \(V'\ge6\)
and the final negative length is at least three by \(\theta'<1\).
Hence \([X^2]H_f=[X^2]E_f=2\), so the first comparison in
(11) gives \(u_g\ge5\).
The second comparison therefore extends the displayed congruence
to modulus \(X^4\), requiring
\[
                    P_0^2 T_f\equiv1-X+X H_f\pmod{X^3}.
\]
This is impossible. The reversed lower left list \(T_f\)
starts with \(1,2,3\) by the single-run formula, giving quadratic
coefficient two on the left and one on the right.
This finishes the proof that exactly one upper degree is at most one.

## The remaining outside powers

Label the pieces so \(u_g=1-j_0\le1,\ u_h\ge3\), and set
\(h=f^*\). Both \(\chi\) vanish. The matching top coefficients
of \(J,pN_0\) force \(\eta=1\) on \(g\). Write \(\nu\) for the
sign on \(f\), and keep \(N,N',q,Q\) as in (7).
We have
\[
  H=2+u_h,\qquad s-t=j_0,\qquad
  E=2-2j_0-N,\qquad E'=2-j_0-N-e .
\]
Use (7) for positive \(\nu\). For general \(\nu\) replace \(Q\)
by \(\nu Q\) in the signed denominators (including in
\(\theta'=\alpha'+\gamma'-2\nu/Q\) and \(\Delta_0=1/q-\nu/Q\)).
The unsigned diagonal ratios do not change. By (4), \(v>0\).

Now \(F\) has top degree \(H-1\) and coefficient
\(\delta(1+[j_0=0])\). By (5), \(u_f\ge-1\). Comparing \(F,G\)
in (1), we get just the following possibilities:
\[
\begin{array}{c|c|c|c}
 u_f&\nu&s&t\\\hline
 -1&1&j_0+1&1\\
 1&1&j_0&0\\
 \ge2&\pm1&j_0&0\quad(j_0\ge1)
\end{array}                                                           \tag{12}
\]
Indeed for \(u_f=-1,0\), \(G\) has degree \(H+1,H\) respectively
and must have leading sign \(\delta\) by (4), giving \(\nu=1\).
At \(-1\) it leads in the third comparison of (1). At zero its
coefficient adds to that of \(pF\), giving a normalized coefficient
\(2+[j_0=0]\), which would require both \(j_0>0\) and \(i=j\)
at degree \(H\), incompatible with \(s=j_0,\ t=0\).
For \(u_f=1\), negative \(\nu\) would make \(G\) lower than \(F\).
For \(u_f\ge2\), the two leading coefficients in \(F-G\) must
cancel since otherwise \(j_0=0\) gives the wrong sign. In both
cases \(pF\) leads in the third comparison, giving the last two rows.

## The row \(u_f=-1\)

Here \(V'\ge5\) since the central sign is positive, \(Q\ge N'\ge7\)
and \(N=N'+4-j_0-e\). Write
\[
       X_1=\frac{N+j_0-2+\theta'}q,\qquad
       X_2=\frac{N'+2+j_0+\theta}Q .
\]
Since \(A=qQv>0\), the congruence in (2) gives \(z\ge0\), and
\[
 \frac{29}{11}v\le\frac{R}{qQ}
   =(1-\alpha+\gamma')(1+j_0+\gamma-\alpha')+\Delta_0^2
   <X_1+X_2-1\le 1+j_0/q+(j_0+4)/Q .                                  \tag{13}
\]
Here \(R/A\ge(D-1)/M\). Thus \(j_0\le2\). Indeed \(v\ge j_0-2\),
and for \(j_0\ge5\) this fails even with \(q=1\).
At \(j_0=3,4\), \(V\ge7-j_0\), so use \(q\ge9-j_0\).
It follows that \(N\ge19\) and \(v<3/4\).

Let \(k_g,k_f\) count positive runs and \(z_f\) the unit negative
end runs of \(f\). Write \(I_g,L_g,I_f,L_f\) for initial and final
negative lengths, both equal to the full length for a pure power.
The linear terms in the first and third comparisons of (1) give
\[
   z_f=k_g+[j_0\ge1],\qquad
             k_f=[I_g=1]+[I_f=1]+[j_0=0].                             \tag{14}
\]
In detail, for \(J\) compare \(k_g+k_f-z_f\) with
\(-1+[j_0=0]+k_f\). For \(p^2Z_0\) the large outside slot gives
\(k_g+k_f-[I_g=1]-[I_f=1]\), while the smaller slot is at
least two degrees down. The right side has \(k_g-1\) from
\(G\) and \(1+[j_0=0]\) from \(pF\).
Here \(u_h=N'+2\), so no boundary terms enter.

* At \(j_0=2\), \(g\) is mixed with \(V\ge5\).
  Thus \(k_g=1,z_f=2\). A unit initial run on \(g\) gives
  \(\theta\ge5/6\), contradicting \(v<3/4\).
  Otherwise \(\alpha<1/2,\ \gamma'>1/2\), so the middle
  expression of (13) exceeds two. But
  \(1+2/19+6/7<2\).
* At \(j_0=1\), if \(g\) is pure then \(z_f=1\) and (14)
  requires \(f=B_0 a^{V'}B_0^j\) before the center.
  Since \(\theta'<1\), the formula
  \(\theta'=V'(j+1)/((V'+1)j+1)\) gives \(j\ge V'\).
  Hence \(X_1<1,\ X_2\le14/31\), whereas
  \(R/(qQ)>1-1/N\).
* Still at \(j_0=1\), if \(g\) is mixed, then \(V\ge6\),
  \(k_g=1,z_f=2\). For \(I_g=1\), we have \(k_f=2\).
  If also \(L_g=1\), then \(\theta=2-4/N\) contradicts
  \(v<3/4\). Otherwise
  \[
        X_1\le (V+4)/(2V+3)\le2/3,\qquad
        X_2\le (V'+J'+5)/(2V'J'-3V'+2)\le13/17 ,
  \]
  where \(J'\ge3\) counts the negative letters and we used
  [the two-run shear bound](four-strand-opposite-powers.md#integral-estimates).
  This contradicts \(R/(qQ)>1/2\) by \(\gamma'>1/2\).
  For \(I_g\ge2\) we have \(k_f=1,\ \alpha'=\gamma'=1-1/Q\).
  Thus \(R/(qQ)>(3/2-1/Q)(1+1/Q)\), while
  \(X_1+X_2-1\le20/35+5/7\) since \(q\ge2N-3\).

Finally \(j_0=0\) gives \(V\ge1,\ k_g=z_f\ge1,\ N\ge21\).
For \(k_g=2\), \(V\ge7,\ k_f\ge2,\ N'\ge8,\ N\ge22\).
Then \(X_2\le12/17\). If the negative count \(J_g\) of \(g\)
is at least four, the two-run bound gives
\(q\ge2VJ_g-3V+2\ge5N-18\), so \(X_1\le22/92\).
For \(J_g=3\) it gives \(q\ge3N-7\), so \(X_1\le22/59\),
but now both final runs are unit and \(R/(qQ)>1/4\).
Both alternatives violate (13).

Thus \(k_g=1,\ z_f=1,\ \theta'<3/2\). If both ends on \(g\)
are unit then \(k_f\ge2,\ N\ge22,\ \theta=2-4/N\).
Now \(R/(qQ)<X_2\le12/17\), too small for (13) since
\(v>1/2-4/22\). Otherwise \(q\ge2N-3\), giving
\(X_1<(N-1/2)/(2N-3)\).
For \(k_f\ge2\), \(J'\ge4,\ N\ge23\), and
\[
                  Q\ge2V'J'-3V'+3 .
\]
Indeed the two-run bound used \(J'-1\) for the product of the
negative counts on the two sides of each positive letter.
At least one letter has both counts at least two since
\(z_f=1\) and there are two or more runs. This gains at least
one. Hence \(X_1+X_2\le22.5/43+13/28<1\).
For \(k_f=1\), (14) gives \(I_g,I_f\ge2,\ L_f=1\).
Thus \(R/(qQ)>1/2\) by \(\alpha,\alpha'<1/2,\ \gamma'>1/2\).
But \(X_2\le(V'+I_f+5)/((V'+1)I_f+1)\le12/13\).
This exhausts the first row of (12).

## The two rows with \(t=0\)

Put \(a_0=j_0=s\) in these rows. For convenience write
\(R_*=R/(\nu qQ)\) and reuse \(X_1,X_2\) as follows:
\[
\begin{gathered}
 v=a_0+\theta-\theta'>0,\quad
 R_*=(\gamma'-\alpha)(a_0+\gamma-\alpha')+(1/q-\nu/Q)^2,\\
 X_1=(N+a_0-2+\theta')/q,\qquad
 X_2=\nu(N'-2u_f+a_0+\theta)/Q,\qquad
 -B/(\nu qQ)=X_1+X_2-1 .
\end{gathered}
\]
Thus \(R_*\ge(29/11)v\), and \(X_1+X_2-1\ge(7/4)v\)
even for \(\nu=-1\). Indeed
\(-B/A=(D+1)/M+(4-3w/M)/A\) and \(|A|\ge4\).
When \(\nu=1\) we also have \(R_*<X_1+X_2-1\).
Here \(Q\ge3\), and \(Q\ge4\) for \(u_f\ge2\).

### Pure \(g\)

A pure piece requires \(a_0\equiv1\bmod6\).
Since \(R_*\le a_0+1+(1+1/3)^2\) and \(v\ge a_0-2\),
we have \(a_0=1,\ g=B_0^N\).
Write \(b_2=\nu Q(1-\theta')\) and use \(b',d'\) for the unsigned
right column of \(f\) at one. Then
\[
 A=N b_2,\qquad R=\nu N(d'-b')-b_2,\qquad B=b_2-N(N+e).
\]
As in (10), \(N\mid4(M-w),\ Mb_2\equiv-w\bmod N\), and
\[
             b_2=-4+\frac{(N+w)(MN+3)}{(D+1)N+M} .                   \tag{15}
\]
For \(N\ge2\) and \(M<101\), the same
[975 divisor cases](../scripts/four-strand-consecutive-powers.py)
give no solutions. For \(M\ge101\) the fraction is positive and
lies between \(4(N-1)/(M+3/M+4/N)\) and \(4.08(N+1)/M\).
It cannot be three, as this would give \(0.72M<N<0.78M\),
so \(5<4(M-w)/N<6\). Thus \(b_2+1\ne0\).
Now \(N\mid4(b_2+1)\) gives \(N\le12+16.32(N+1)/M\),
hence \(N\le14\), making the fraction smaller than one.

For \(N=1\) the fraction is zero at \(w=-1\) and
\(8/(M+1)\) at \(w=1\). Thus \(w=-1,\ b_2=-4,\ z=0\).
This time \(D_g=y^{-1},\ rd-D_g=-yp\), giving
\[
          E_{\rm exch}/L=y(r-\tau_x)/d,\qquad x=h a^{-1}.
\]
Indeed \(i=0,\ j=-1\) in the original outside slots, and
\(e_x=e+1\). Thus \(A=2-\tau_x(1)\), so again \(\tau_x(1)=6\),
while \(\tau(1)=2-M\). By the same shear argument as for the
starred unit, \(\deg\tau_x\le(e+1+5)/2,\ \deg\tau\le(e+M-3)/2\),
using absolute trace for the latter. The degree \(M+1\) of
\(\Pi E_{\rm exch}/L\) is again impossible.

### Coefficients for mixed \(g\)

Now \(a_0\le3\). At \(a_0\ge5\) this follows by comparing
\((29/11)(a_0-2)\) with \(a_0+1+(1/3+1/3)^2\).
At \(a_0=4\), \(V\ge3,\ q\ge5\). For \(u_f=1\) the square
in \(R_*\) is at most \(1/9\), and otherwise at most
\((1/5+1/4)^2\), again impossible. In particular for
\(a_0\ge1\) the positive letter count satisfies \(V\ge7-a_0\),
as \(u_g=1-a_0\) and the central sign is positive.

Write \(n=u_h=1-\deg_-D_f\), so \(n=N'\) for \(u_f=1\).
Use \(E_{2,g},H_{2,g}\) for the quadratic coefficients at the
low and high ends of \(D_g\), and similarly on \(f\).
Comparing the linear terms in \(pN_0,J\) gives
\[
           z_f=k_g+[a_0\ge1]+\nu[n=3].                               \tag{16}
\]
Indeed \(P_0 E_g H_f\) has linear coefficient \(k_g+k_f-z_f\).
The normalized high list for \(rd-D_g\) is
\((1-X)R_0+X^{1+a_0}H_g\), and for \(rd-D_h\) it is
\(E_f-\nu X^{n-2}(1-X)R_0\). For \(a_0\ge1\), the third
comparison in (1) also gives
\[
             z_f=[I_g=1]+[I_f=1]+[u_f=1].                            \tag{17}
\]
Indeed the linear coefficient on the left is
\(k_g+k_f-[I_g=1]-[I_f=1]+[a_0=1]\).
On the right the terms \(pF,G,p^2d^2\) give
\(k_f-2+[a_0=1],\ 1+[u_f=1],\ -\nu[n=3]\).
These formulas also apply to a pure \(f\) of length at least four
with \(k_f=z_f=0\), which (16) excludes.

We will use
\[
                    H_{2,f}-E_{2,f}\ge1-k_f\qquad (z_f=2).            \tag{18}
\]
In the [positive matrix calculation (10)](four-strand-exchange-detection.md#representatives-and-the-two-ends-of-the-polynomial),
the difference of the two lists is
\((1-X)(C-U-P_{22}/X)\). Here \(C-U\) starts in degree at
least two with nonnegative coefficients. For a single initial
and final negative letter, \(P_{22}/X\) starts with \(X\) and
its quadratic coefficient is at most \(k_f\). To see this,
strip the final \(a^v B_0\). The expression is
\(X s_v C_{\rm prev}+X^v (P_{\rm prev})_{22}\), with
\(s_v=1+\cdots+X^{v-1}\), where the preceding lower left list
has linear coefficient \(k_f-1\). The second term contributes
at order two only for \(v=1\) with preceding word \(B_0\).
This proves (18).

### A positive outside difference

Suppose \(a_0\ge1\). First treat the ordinary coefficient comparison,
meaning \(n\ge4\) and excluding \(n=4,\nu=-1\).
By (16) we have \(k_g=1,\ z_f=2\). The quadratic comparison
in \(pN_0,J\), using the lists above, gives
\[
       E_{2,g}+H_{2,f}-E_{2,f}=1+[a_0=1]-k_f-\nu[n=4].
\]
Hence \(E_{2,g}\le[a_0=1]\) by (18).
But \(E_{2,g}=1+[I_g\ge2]+[L_g\ge2]\).
Thus \(a_0=1,\ I_g=L_g=1,\ \theta\ge3/2\).
This requires \(v\ge1/2\), while \(R_*\le2/q+(1/q+1/Q)^2\)
with \(q\ge8,\ Q\ge3\), a contradiction.
At \(n=3,\nu=1\), (16) alone is impossible.

It remains to consider \(n=3,4,\ \nu=-1\). Here \(u_f\ge2\),
and the central exponent of \(f\) is positive and odd because
its low degree is \(1-n\), with at least two negative letters.
Thus the negative count \(J'\ge n+2\ge5\) and
\[
                X_2=(N'-2(n-1)-a_0-\theta)/Q<1/2
\]
by \(Q\ge2N'-3\).

* For \(z_f=1\), (16) gives \(n=3,\ k_g=1\).
  We have \(Q\ge9,\ \theta'\le3/2+1/(2Q)\) since
  \(I_f Q\alpha'\le Q-1,\ L_f Q\gamma'\le Q-1\).
  At \(a_0\ge2\), \(v\ge2-\theta'\ge4/9\), whereas
  \(X_1\le1+a_0/q\). More precisely for \(a_0=2\),
  \(q\ge7,\ X_1\le1+\theta'/7\), giving
  \(X_1+X_2-1<7v/4\). For \(a_0=3\) use \(q\ge6\)
  and \(v\ge3-\theta'\).
  At \(a_0=1\), two unit ends on \(g\) give
  \(\theta\ge3/2,\ X_1\le1+1/8\), again impossible.
  Otherwise \(X_1\le(N+1)/(2N-3)\le2/3\), since \(N\ge9\).
  Hence \(v<2/21,\ \theta<2/3\), forcing both negative ends
  of \(g\) to have length at least two. But then
  \(X_1\le(V+5)/(4V+4)<1/2\) by the single-run formula.
* For \(z_f=2\), \(f\) must have at least two positive runs.
  Thus \(Q\ge2V'J'-3V'+2\), giving \(X_2<1/3\)
  for \(V'\ge2,\ J'\ge5\). If \(k_g=1\), (17) gives \(I_g=1\).
  At \(a_0\ge2\), \(\theta\ge4/5\) contradicts
  \(X_1+X_2-1< a_0/q+1/3\), since \(q\ge6\).
  At \(a_0=1\) two unit ends give \(v\ge1/2\) and
  \(X_1\le1+1/8\). Otherwise \(X_1\le2/3\), again impossible.
  Finally \(k_g=2\) gives
  \(X_1\le (V+J_g+a_0)/(2VJ_g-3V+2)\), where \(J_g\)
  counts negative letters. This is at most \(1/2\) if
  \(J_g\ge4\) or \(a_0=1\), using \(V\ge7-a_0\).
  For \(J_g=3,\ a_0\ge2\) both ends are unit,
  so \(v\ge\theta>1-2/q\), whereas \(X_1\le10/14\).
  This completes the exclusion when \(a_0\ge1\).

## Equal outside powers

Only \(a_0=0,\ u_g=u_f=1,\ \nu=1\) remains, with \(i=j=-1\).
Thus \(N=N'-e\ge N'+10\) and both positive counts are
\(1\bmod6\). We have
\[
  \theta>\theta',\qquad
  \frac{29}{11}(\theta-\theta')\le
   (\gamma'-\alpha)(\gamma-\alpha')+(1/q-1/Q)^2
    <\frac{N-2+\theta'}q+\frac{N'-2+\theta}Q-1.                       \tag{19}
\]
Equation (16) gives \(k_g=z_f-[N'=3]\).

### One positive run on \(g\)

Write \(g=B_0^I a^V B_0^L\) before the center.
The quadratic comparison of \(pN_0,J\) gives
\[
 H_{2,f}-E_{2,f}=[V=1]+[N'=3]-[N'=4].
\]
Indeed \(1+H_{1,g}-E_{2,g}=[V=1]\), and the factor
\(P_0 E_g\) has zero linear coefficient.

For \(N'=3\), \(f=B_0 a B_0\) gives \(H_{2,f}-E_{2,f}=1\)
so \(V\ge7\). If at least one of \(I,L\) is one,
then \(\theta\ge7/8\), while \(\theta'=\alpha'=\gamma'=2/3\).
The middle expression of (19) is at most \(2/9+1/9\),
too small. Otherwise \(X_1\le(V+4-4/3)/(4V+4)<1/3\),
and \(X_2=(1+\theta)/3\le2/3\).

For \(N'\ge4\), \(z_f=1,\ \theta'<3/2\).
Both \(I,L\) cannot be one. This would give
\(\theta=2-4/N\), but the middle expression of (19) is at most
\(1/N+1/Q^2\) since \(\alpha=\gamma=1-1/N\), \(Q\ge5\).
Thus \(q\ge2N-3\). If \(Q\ge2N'+3\), then
\[
 X_1+X_2<\frac{N-1/2}{2N-3}+\frac{N'}{2N'+3}<1 .
\]
This covers two or more positive runs on \(f\) by the shear bound,
as \(V'\ge7\) and there are at least four negative letters.

For a single positive run on \(f\), call its longer negative
length \(j\ge2\). The left side of the quadratic comparison is
\([j\ge3]-[V'\ge2]\) by the single-run formulas.
Thus \(V'\ge7\) requires \(j\ge3\), giving the same
\(Q\ge2N'+3\). If \(V'=1\), both \(j=2\) and \(j\ge3\)
force \(V=1\). Now \(\theta'=(Q+1)/(2Q)>1/2\).
Both \(I,L\ge2\) give \(\theta\le1/2\). A unit end gives
\(q=2N-3>2N'-3=Q\), hence \(\theta=(q+1)/(2q)<\theta'\).
This exhausts the single-run case.

### Two positive runs on \(g\)

Here \(z_f=2,\ V\ge7,\ q\ge3N-7\).
If \(f\) has at least two positive runs then \(V'\ge7\) and
\(Q\ge3N'-7\). Since \(N'\ge10,\ N\ge20\),
\(X_1+X_2\le20/53+10/23<1\). Thus \(f=B_0 a^{V'} B_0\)
before its center, with \(Q=N'=V'+2\ge9\).
Then \(\theta>\theta'=2-4/Q>3/2\) forces
\[
                       g=B_0 a^v B_0^j a^{v'} B_0
\]
before the center. Put \(V=v+v'\). The quadratic comparison
gives \(E_{2,g}=3\) since \(H_{1,f}=0,\ H_{2,f}=E_{2,f}=1\)
and \(H_{1,g}=1\). The shear product gives
\[
        E_{2,g}=1+[v\ge2]+[v'\ge2]+[j\ge2].
\]
For example, in the notation of (10) of the exchange proof the
upper left list is \(1+X s_{v'}+X s_v C_{\rm tail}\) with
\([X]C_{\rm tail}=1+[j\ge2]\) on \(B_0^j a^{v'} B_0\).
The unit initial run makes the low list agree with the upper
left list through degree two.

Multiplying at one in (7) gives
\[
\begin{gathered}
 q=j(v+1)(v'+1)+V+2,\qquad A=4q-Q(j(V+2)+4),\\
 R=j(V+2-Q),\qquad R+B=2j(V+2)-Q(N+j)+8 .
\end{gathered}
\]
If \(j\le3\), then \(R+B\le-3N+8\), whereas
\(z=(R-wM)/D\le N/10+1\) and \(R+B=-4-z\).
This is impossible for \(N\ge19\). Thus \(j\ge4\).
The quadratic comparison now forces one of \(v,v'\) to be one,
so \(q=2jV+V+2\). But
\[
                 \frac{4q}{j(V+2)+4}<8+4/j\le9\le Q ,
\]
contradicting \(A>0\). This finishes the exclusion for \(k\ge6\).
