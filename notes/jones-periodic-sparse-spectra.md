# A prime power test for annular lifts with few nonzero eigenvalues

Let \(D\) be an annular knot of winding one with \(W=2r+1\)
intersections at a radial cut. In the [standard blocks](jones-periodic-traces.md#the-annular-trace)
assume the following on the **single-copy** matrices over the generic
function field. Count eigenvalues with algebraic multiplicity.

* The block with one free strand has at most two nonzero eigenvalues.
* Each block with \(2j+1\) free strands for \(j>0\) has at most one.

Put \(J=\{j>0:\text{the corresponding block is not nilpotent}\}\).
It is enough to check the characteristic polynomials, with no
diagonalizability condition.

**Theorem (paper proof).** Suppose \(n\ge4\), \(n>\max J\) (use
zero for the empty set), and either

* some prime power \(d>1\) dividing \(n\) divides **none** of the
  indices in \(J\), or
* \(4\mid n\).

Then \(V_{D_n}=1\) forces the characteristic polynomials of the
base to be exactly those of [the core criterion](jones-periodic-traces.md):
all eigenvalues zero except a single 1 in the block with one free
strand. Consequently every lift has core annular bracket.

In particular it suffices that a prime power dividing \(n\)
exceed \(r\). For any fixed width the periods not covered divide
\(\operatorname{lcm}(1,\ldots,r)\). At \(W=5\) all \(n\ge4\) are
covered, and at \(W=7,9\) only \(n=6\) among those periods can
escape the test. The winding hypothesis is automatic if \(V_{D_n}=1\)
and a prime power dividing \(n\) exceeds \(r\), by the
[winding theorem](jones-periodic-annulus.md). These conclusions
require the spectral hypotheses above. The
[unrestricted large-period result](jones-periodic-traces.md)
has no such hypotheses.

Even when these period tests miss, the
[coefficient and order calculation](jones-periodic-content.md#one-candidate-from-two-copies)
gives **at most one candidate** for \(n>\max(1,\max J)\) outside
the core case, computed from the first two copies.

## The equation

Write \(b,c\) for the trace and second elementary symmetric function
on the lowest block, and \(a_j\) for the other nonzero traces.
These are integral Laurent polynomials in \(t\), by triangularity of
the annular expansion for the first two powers, Newton's identity
for \(c\), and integrality over the original bracket variable.
At \(t=1\) we have \(b(1)=1,\ c(1)=a_j(1)=0\), since all powers
have winding one. The Jones equation is
\[
  P_n(b,c)+\sum_{j\in J} U_j(t)a_j^n=1,\qquad
             U_j=t^j+t^{j-2}+\cdots+t^{-j}.                       \tag{1}
\]
Here \(P_n\) is the same quadratic trace recurrence as in the
[prime weight proof](jones-periodic-three-weight.md).
Only the leading monomial of each weight will matter at either
end. The degrees \(j+n\deg a_j\) are mutually distinct and
not divisible by \(n\), since \(0<j<n\). The same holds after
reduction modulo any prime, among surviving terms.

## Use all the copies of a prime at once

Fix \(d=p^a\mid n\) as in the first case, increasing \(a\)
to \(v_p(n)\) if needed. Put \(k=n/d,\ m=n/p,\ x=P_k(b,c)-1\).
We claim \(p\mid x,a_j,c,b-1\). Modulo \(p\) equation (1) becomes
\[
                         x^d+\sum_j U_j a_j^n=0 .
\]
Since no \(j\) is divisible by \(d\), the degrees of the nonzero
summands are distinct. Hence \(x,a_j\) vanish modulo \(p\).

With \(R_p,H_p\) as in [the three-intersection calculation](jones-periodic-three-weight.md#start-with-one-prime),
over the integral polynomial ring we have
\[
 P_n(b,c)=(1+x)^d-p R_p((1+x)^{d/p},c^m)+p^2 Q(x,c)              \tag{2}
\]
for an integral polynomial \(Q\). In fact
\(P_m=P_{d/p}(1+x,c^k)\equiv(1+x)^{d/p}\bmod p\).
Taking the \(p\)-th power of congruent polynomials gives congruence
modulo \(p^2\), and \(P_n=P_m^p-p R_p(P_m,c^m)\). This proves (2).
Using it in (1) modulo \(p^2\) now gives \(H_p(c^m)\equiv0\bmod p\).
As before \(c(1)=0\) forces \(p\mid c\), and \(b(1)=1\) forces
\(b\equiv1\bmod p\) since \(b^k\equiv1\).

If \(c\ne0\) choose a growing end by inverting \(t\) if necessary.
Take the [first weight](jones-periodic-three-weight.md#the-first-weight)
where any of these bounds is attained:
\[
  w_s(c)\le0,\qquad d\,w_s(x)\le-1,\qquad
                      js+n w_s(a_j)\le-1\quad(j\in J).
\]
They start strict. Use \(s=u/v\) in lowest terms with \(u,v>0\).
At weight \(-1\), equation (2) loses the \(p^2 Q\) term and every
intermediate term of the binomial expansion, by \(p\)-divisibility.
In (1) only the highest weight monomial of each \(U_j\) can
contribute. Thus in the residue field
\[
                 X^d+\sum_j t^j A_j^n=H_p(C^m),                   \tag{3}
\]
where \(X,A_j,C\) retain just the first digits at the respective
bounds. We must have \(C\ne0\), since otherwise the nonzero terms
on the left have distinct degrees and at least one must occur.

Write \(C=C_0(Y)\), \(Y=t^v\), with \(C_0(0)=0\).
Every exponent \(l\) of \(F=H_p(C_0^m)\) satisfies
\(ul+1\equiv0\bmod p\). Indeed the term \(t^{vl}\) comes from
\(X^d\), or \(t^j(A_j^m)^p\). In the former case \(vl=di\)
and \(ul+1=d v_p(x_i)\), in the latter \(vl=j+pi\) and
\(ul+1=p v_p((a_j^m)_i)\). This is the same restriction as for
one higher block. The Frobenius powers must be kept in the
initial separation step: using only \(p\) instead of \(d\)
could permit ties at indices divisible by \(p\).

For \(p\ge5\) the [nonlinear obstruction](jones-periodic-three-weight.md#why-a-single-nonzero-exponent-class-is-impossible)
applies immediately. For \(p=2,3\) we have \(F=C_0^m\) and can
exclude \(p\mid m\) since \(F\) is not a \(p\)-th power. Thus
\(d=p,\ k=m>1\), and reduction at weight zero gives
\(P_m(B_0,C_0)=1,\ B_0(0)=1\) as in that proof. Odd \(m\)
is excluded there. For even \(m\) we must have \(p=3\).
Put \(T=P_{m/2}(B_0,C_0)\), so
\[
                    (T-1)(T+1)=2 C_0^{m/2},\qquad T(0)=1.
\]
Every nonzero root of \(C_0\) has multiplicity divisible by three,
since \(F\) has that property and \(3\nmid m\). All roots of
\(T+1\) are nonzero and \(T-1,T+1\) are coprime. Hence \(T+1\)
is a cube over the algebraic closure, so \(T\) and \(C_0^{m/2}\)
are cubes as well. This contradicts the exponent restriction.

Thus \(c=0\). The distinct highest degrees in (1) now force
\(J=\varnothing\): if any \(a_j\ne0\), take an end where it
grows. The top positive degree cannot cancel against \(b^n\).
Finally \(b^n=1,\ b(1)=1\) imply \(b=1\).

## Multiples of four

Let \(\lambda,\mu\) be the two roots for \(P_n\).
At a chosen end their maximal growth \(h\) is
\(\max(\deg b,\tfrac12\deg c)\). For \(4\mid n\) the growth
of \(\lambda^n+\mu^n\) is exactly \(nh\): cancellation would
require a ratio of leading coefficients of degree at most two
whose \(n\)-th power is \(-1\), as in the
[original proof](jones-periodic-three.md#the-scalar-vanishes-at-periods-divisible-by-four).
Take an end with some \(a_j\) growing if \(J\ne\varnothing\).
The unique largest higher degree can tie \(nh\) only if
\(h\) is strictly half-integral and \(j=n/2\). But then
\(\deg b<h\), and the leading coefficient of \(P_n\) is
\(2(\operatorname{lc} c)^{n/2}>0\). The higher leading
coefficient is positive as well. Hence \(J=\varnothing\).
It follows that \(h=0\) at both ends, so \(b,c\) are constants
and their values at one finish the proof.
