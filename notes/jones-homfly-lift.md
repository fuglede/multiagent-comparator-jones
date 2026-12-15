# Reconstructing the first part of HOMFLY from the Jones polynomial

Here **canonical genus** is the minimum genus of a Seifert
algorithm surface over all diagrams of the knot.

**Theorem.** Two knots of canonical genus at most two with
the same ordinary Jones polynomial have the same HOMFLY
polynomial. In particular **Jones detection and HOMFLY
detection are equivalent in this class**. The separate
[canonical genus proof](jones-genus-two-cover.md) establishes
Jones detection in this class, and hence both assertions.

There is also a sign restriction, including for **isolated**
solutions of the [crossing twist problem](jones-crossing-rank.md).
For every diagram \(D\) of positive diagram genus \(g\) with
Jones polynomial one,
\[
                 2\min(c_+(D),c_-(D))\ge g+1.                  \tag{1}
\]
One can improve this using the canonical genus or even the
actual HOMFLY degree of the knot, as below.
When the negative crossings all belong to
[one interlacement class](jones-one-negative-class.md),
a counterexample would require at least \(g+1\) such crossings.

We give an integral formula with [an implementation](../scripts/jones-homfly-lift.py).
The [Lean module](../Proofs/JonesHomflyLift.lean) checks the
substitution and degree arithmetic. The skein, divisibility
and degree arguments are on paper.

## The exact remainder

Use \(v^{-1}P_+-vP_-=zP_0\), \(P_{\bigcirc}=1\).
On knots write \(P=P(x,u)\) with \(x=v^2,\ u=z^2\).
Thus \(P\in\mathbb Z[x^{\pm1},u]\), and in our conventions
\[
 P(x,a)=1,\qquad P(t^2,t+t^{-1}-2)=V(t),\qquad
                            a=x+x^{-1}-2 .
\]
For the first identity \(z=v^{-1}-v\) makes the constant
invariant solve the skein relation with normalization one.
For the second use \(v=t,\ z=t^{1/2}-t^{-1/2}\).
The parity and nonnegative knot \(z\)-degree also follow by
resolving to descending unlinks. Each smoothing contributes
one \(z\) and switches component parity, while an unlink
with \(b\) components contributes
\(((v^{-1}-v)/z)^{b-1}\). At least \(b-1\) smoothings
are required to reach it from a knot. The changing powers
of \(v\) are even at switches and odd at smoothings.

Set \(U=t+t^{-1}-2\). Form
\[
       W(t)=\frac{V(t)-1}{U(U+3)}
           = E(t^2)+t\,O(t^2)
\]
by separating even and odd powers. Then \(B(x)=O(x)/(1+x^{-1})\)
is an **integral Laurent polynomial**. Put
\[
             P_*(x,u)=1+(a-u)\big(E(x)+(u+2)B(x)\big).
\]
There exists a unique integral Laurent polynomial in \(x\)
with polynomial dependence on \(u\), denoted by \(R\), such that
\[
  \boxed{\quad P=P_*+(a-u)(a-u^2-4u)R.\quad}                    \tag{2}
\]

Indeed factor \(a-u\) out of \(P-1\), then divide the quotient
by \(a-u^2-4u\), whose leading coefficient is a unit.
Write the remainder of this division as \(E+(u+2)B\).
On the Jones specialization \(a=U^2+4U\), so the remaining
coefficient of \(E+(U+2)B\) is \(U(U+3)\). Since
\(U+2=t(1+t^{-2})\), the displayed divisions in the construction
of \(W,E,B\) are exact and uniquely recover the remainder.
This gives a direct reconstruction over the integers, without
dividing by a numerical specialization at which roots may coincide.

By [Morton's degree bound, as recalled in §7 of Stoimenow](https://arxiv.org/pdf/math/0003172#page=24),
\(\deg_u P\le g=(c(D)+1-s(D))/2\), with \(s(D)\) the number
of Seifert circles. Thus \(R=0\) at canonical genus at most
two and otherwise \(\deg_u R\) is at most canonical genus
minus three, if nonzero. This proves the theorem.
Setting \(x=1\) gives the Conway polynomial in \(u=z^2\)
as \(P_*(1,u)+u^2(u+4)R(1,u)\).
For Jones one this is \(1+u^2(u+4)R(1,u)\).

## The sign bound

Suppose \(V=1\). Then \(P_*=1\). By [the Morton inequalities
(2.3)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/894BD7056456F2CAFC32965EED4AF5D2/S1446788713000050a.pdf#page=3),
\[
            \min\deg_x P\ \ge\ (w(D)-s(D)+1)/2=g-c_-(D).
\]
Write \(\ell=\min\deg_x P\), and \(G=\deg_u P\). If \(\ell>0\),
then \(P\ne1\) and in (2) we have
\[
  P-1=F(x,u)\,x^{-2}R,\quad
  F=(1-(u+2)x+x^2)(1-((u+2)^2-2)x+x^2).
\]
Since \(F(0,u)=1\) and \(P-1\) has lowest \(x\)-degree zero,
\(x^{-2}R\) has no negative powers of \(x\). Modulo \(x^\ell\)
it must agree with \(-1/F\).

The coefficient of \(x^j\) in \(1/F\) is monic of degree
\(2j\) in \(u\). For each quadratic factor \(1-bx+x^2\)
the inverse coefficients obey \(p_0=1,\ p_1=b,\ p_j=b p_{j-1}-p_{j-2}\),
so are monic of degree \(j\) in \(b\). In the product the
highest degree in \(u\) comes uniquely from taking all \(j\)
powers from the second inverse. At \(j=\ell-1\) this gives
\[
                         2(\ell-1)\le G-3.
\]
Thus \(\ell\le\max(0,\lfloor(G-1)/2\rfloor)\), treating
\(G=0\) by the same conclusion since then \(P=1\).
Apply the argument also to the mirror to obtain
\[
   \min(c_+,c_-)\ \ge\
                 g-\max(0,\lfloor(G-1)/2\rfloor).
\]
One may replace \(G\) by any upper bound, including the genus
of a **different** diagram. Taking \(G\le g\) gives (1).
The endpoint \(g=2c_-\) with \(g>0\) is excluded even though
the direct degree estimate \(2(g-c_-)-g\) for the least Jones
exponent would allow it.

## Examples

~~~sh
python3 -S scripts/jones-homfly-lift.py --self-test
python3 -S scripts/jones-homfly-lift.py '{"1":1,"3":1,"4":-1}'
~~~

The second command gives the trefoil polynomial
\(2x-x^2+x z^2\). The outer keys in the output are exponents
of \(z\), the inner keys exponents of \(x=v^2\).
The checks include the cinquefoil \(T(2,5)\) with a genuine
\(z^4\) term, mirrors and a connected sum. The two-strand
values follow by the skein recurrence. For an input of unknown
canonical genus the output is \(P_*\), with the exact missing
term given in (2).
