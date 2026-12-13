# Three intersections at every period from four on

Let \(D\) be an annular knot meeting one radial cut in three points.
For **any \(n\ge4\)**, if the cyclic lift \(D_n\) is a knot with
Jones polynomial one, then the annular bracket of \(D\) and of
**every** lift is the core bracket. In particular every lift
is a knot with Jones polynomial one. This statement concerns the
polynomials. Whether the base must be an actual core is a separate
detection problem.

This paper proof closes periods **5, 6, 7** in the
[earlier argument](jones-periodic-three.md). It works uniformly,
without bounds on degrees or a Wronskian. The main step is to stop
at the first rational weight where one of three polynomials reaches
its prescribed size. The possible exponents in the leading terms
then contradict a factorization over a finite field.

## Scalar theorem

Define \(P_j(B,C)\) by \(P_0=2,\ P_1=B\) and
\(P_{j+2}=B P_{j+1}-C P_j\). Equivalently this is the sum of
the \(j\)-th powers of the roots of \(X^2-BX+C\). Let
\(a,b,c\in\mathbb Z[t^{\pm1}]\) satisfy
\[
  a(1)=c(1)=0,\qquad b(1)=1,\qquad
          P_n(b,c)+(t+t^{-1})a^n=1.                              \tag{1}
\]
**For \(n\ge4\), these conditions imply \(a=c=0,\ b=1\).**

For the knot assertion, [the winding congruence](jones-periodic-annulus.md)
first forces winding one, and the [three-string block formulas](jones-periodic-three.md#the-equation-over-the-jones-variable)
give exactly (1). The converse for all lifts follows from the same
formulas. Thus we need only prove the scalar assertion. We do not
even need the [doubled-tangle identity](jones-periodic-three-determinant.md).

## Start with one prime

Take the least prime \(p\mid n\), set \(m=n/p\), and write
\[
 x=P_m(b,c)-1,\qquad
 R_p(B,Z)=\frac{B^p-P_p(B,Z)}{p},\qquad H_p(Z)=R_p(1,Z)\bmod p .
\]
The polynomial \(R_p\) is integral by Frobenius on the two roots
(or the recurrence). It has a factor \(Z\), and \(H_p\) has linear
term \(Z\), degree less than \(p\), and is nonlinear for \(p\ge5\).
For instance the coefficient at \(Z^k\) in \(P_p(1,Z)\), for
\(1\le k\le\lfloor p/2\rfloor\), is
\[
                 (-1)^k \frac{p}{p-k}\binom{p-k}{k}
\]
by induction in the recurrence for \(P_j\) with \(j\) in place of
\(p\). In particular \(H_2=H_3=Z\) and the quadratic coefficient
for \(p\ge5\) is \(-(p-3)/2\).

Since \(P_n(b,c)=P_p(1+x,c^m)\), reducing (1) modulo \(p\)
gives \(x^p+(t+t^{-1})a^n=0\). The powers of \(t\) in the two
summands have disjoint residue classes modulo \(p\), even at two.
Thus \(x,a\equiv0\pmod p\). Now divide
\[
       (1+x)^p-1+(t+t^{-1})a^n=p R_p(1+x,c^m)                     \tag{2}
\]
by \(p\) and reduce again. The left side vanishes, giving
\(H_p(c^m)=0\) in the Laurent ring modulo \(p\). Thus \(c\)
is constant modulo \(p\), so zero by \(c(1)=0\). Also
\(b^m\equiv1\pmod p\), so \(b\equiv1\pmod p\).

## The first weight

Suppose \(c\ne0\). By \(c(1)=0\) and inversion of \(t\) if
needed, we may assume \(c\) has a positive exponent. Use
\[
          w_s(f)=\max_i\{s i-v_p(f_i)\},\qquad f=\sum_i f_i t^i
\]
with \(s\ge0\), \(v_p(p)=1\) and weight \(-\infty\) for zero.
Starting at \(s=0\), increase \(s\) to the **first equality**
in any of
\[
         w_s(c)\le0,\qquad p w_s(x)\le-1,\qquad
                          s+n w_s(a)\le-1.                        \tag{3}
\]
All three start strict. This first weight exists and is positive
rational by the finitely many affine terms and the positive exponent
in \(c\). Write \(s=u/v\) in lowest terms, \(u,v>0\).

For clarity, reduction at a specified weight \(d\) for a polynomial
of weight at most \(d\) means retaining only terms attaining \(d\),
replacing the coefficient \(f_i\) by
\(p^{-v_p(f_i)} f_i\bmod p\) and keeping \(t^i\). Write this
polynomial over \(\mathbb F_p\) as \([f]_d\). Reductions add at
a common bound and multiply with addition of bounds. Indeed for
fixed degree and weight the valuation of the coefficient is fixed,
and cancellation of its first digit lowers the weight.

Put \(C=[c]_0,\ X=[x]_{-1/p},\ A=[a]_{(-1-s)/n}\).
In (2) keep weight \(-1\). The intermediate binomial terms
have smaller weight, as does \(t^{-1}a^n\). Hence
\[
                          X^p+t A^n=H_p(C^m).                     \tag{4}
\]
If \(C=0\), the two terms on the left cannot cancel by their
exponents modulo \(p\), contradicting equality somewhere in (3).
Thus \(C\ne0\). Since \(p\mid c_i\), the polynomial \(C\) has
only **positive** exponents divisible by \(v\). Write it
\(C=C_0(Y)\) with \(Y=t^v,\ C_0(0)=0\).

Here is the key restriction. Every exponent \(r\) occurring in the
nonzero polynomial
\[
                        F(Y)=H_p(C_0(Y)^m)
\]
satisfies
\[
                              ur+1\equiv0\pmod p.                 \tag{5}
\]
In fact the corresponding exponent \(vr\) in (4) comes either
from \(pi\) for \(i\) in \(X\) or \(1+p i\) for \(i\) in \(A^m\).
In the first case \(ur+1=p v_p(x_i)\), by equality in the middle
bound of (3). In the second \(ur+1=p v_p((a^m)_i)\), by the last
bound and multiplication of reductions. This proves (5) without
any case distinction on divisibility of \(u,v\).

## Why a single nonzero exponent class is impossible

By (5), \(p\nmid u\) and all exponents of \(F\) have the same
**nonzero** residue modulo \(p\). Thus \(F\) is not a \(p\)-th
power, but every nonzero root over the algebraic closure has
multiplicity divisible by \(p\): factor out a power of \(Y\)
and use Frobenius on the remaining polynomial in \(Y^p\).

If \(p\ge5\) choose a nonzero root \(\alpha\) of \(H_p\), possible
since its linear term is \(Z\) and its degree is greater than one.
Its multiplicity is less than \(p\). Every root of
\(C_0^m-\alpha\) is nonzero, and its multiplicity in \(F\) is
its multiplicity in \(C_0^m-\alpha\) times the multiplicity of
\(\alpha\). Thus \(C_0^m-\alpha\) is a \(p\)-th power over the
algebraic closure. So is \(C_0^m\), and then \(F\), a contradiction.

For \(p=2,3\) we have \(F=C_0^m\). We can assume \(p\nmid m\)
since otherwise \(F\) is already a \(p\)-th power. Here \(m>1\).
We need one extra identity,
\[
                          P_m(B_0,C_0)=1                          \tag{6}
\]
over \(\mathbb F_p[Y]\) with \(B_0(0)=1\). Indeed \(w_s(b)\le0\),
since for positive weight the leading \(b^m\) in \(P_m\) would
strictly dominate every other term, contradicting (3). Thus take
weight zero in \(P_m(b,c)=1+x\), with \([b]_0=B_0(t^v)\) as
\(b\equiv1\pmod p\).

Our prime choice makes \(m\) odd: if \(n\) is even then \(p=2\)
and we have already disposed of \(p\mid m\). Thus \(B_0\) divides
\(P_m(B_0,C_0)\), so \(B_0=1\). But \(P_m(1,Z)\) has linear
coefficient \(-m\ne0\), impossible at nonconstant \(C_0\).

This proves \(c=0\). If \(a\ne0\), choose the end where \(a\)
has positive degree by \(a(1)=0\). Then \(b^n=1-(t+t^{-1})a^n\)
has degree \(1\bmod n\), impossible. Finally \(b^n=1,\ b(1)=1\)
give \(b=1\).

## The two small exceptions are real for the scalar problem

At \(p=2\) or \(3\) take any nonzero Laurent polynomial \(a\)
divisible by \(p(t^2-1)\) and put
\[
                       b=1,\qquad c=(t+t^{-1})a^p/p .
\]
Then (1) holds at \(n=p\), including the matching values at one.
Even \(c(-1)=a(-1)^2=0\) holds. These are formal triples, with
no tangle realization asserted. Ruling out geometric examples
at these two periods needs more input than (1).

## The exact alternatives for proper periods

The set of \(n>1\) satisfying (1) is one of
\[
           \varnothing,\qquad \{2\},\qquad \{3\},\qquad
                                 \{2,3,4,\ldots\}.
\]
It remains only to exclude simultaneous 2 and 3 without all the
others. Near \(t=1\) choose the real analytic roots \(\lambda,\mu\)
of \(X^2-bX+c\) with values 1 and 0. If \(a,\mu\) are not both
identically zero, let \(d>0\) be the smaller of their vanishing
orders. The equation for three implies \(1-\lambda^3\) has order
at least \(3d\), hence so does \(1-\lambda^2\). But the equation
for two gives
\[
                  1-\lambda^2=\mu^2+(t+t^{-1})a^2
\]
of order exactly \(2d\) since the leading real squares cannot
cancel. Thus \(a=\mu=0\) and \(\lambda=1\), as required.

In particular the [period checker](../scripts/jones-periodic-three.py)
needs just the base data and the two small trace recurrences.

## Lean verification of the first-weight obstruction

[The Lean module](../Proofs/JonesPeriodicWeight.lean) gives an
alternative to the root argument for \(p\ge5\). Set
\(E=uY\,d/dY\), \(D=C_0^m\) and \(h=-(p-3)/2\) in the residue field.
The two possible sources of each monomial in (4) imply
\(F+EF=0\) by (5). Write \(F=D+hD^2+D^3 Q\).
First \(D\mid ED\), by reduction of this last differential equation
modulo \(D\). Then \(D^2\mid D+ED\), by using \(D\mid ED\) in
the quadratic term. Since \(\deg ED\le\deg D\), we have \(ED=-D\).
Substitution gives \(D^2(-h+D(EQ-2Q))=0\), impossible since
\(D\) has positive degree and \(h\) is a nonzero constant.

The checked statements use a commutative ring with polynomial
degree and derivation rules as explicit hypotheses.

* `first_weight` proves the Euler equation from the two integer
  systems for the sources of a list of terms.
* `no_large_prime` combines this with the degree argument.
* `no_power` excludes a nonzero \(p\)-th power in the Euler equation.
* `odd_factor` excludes (6) directly from the quadratic trace
  recurrence, including the factor \(B_0\) and the linear coefficient.

The construction of the weighted reductions from (1), their
polynomial interpretation, and the knot implications are paper
proofs. The module checks the algebraic contradictions at those
reductions.
