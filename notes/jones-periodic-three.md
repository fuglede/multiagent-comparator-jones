# Three intersections with a radial cut

Let \(D\) be an arbitrary annular knot meeting one radial cut
three times. In particular arcs going backwards, local knots and
tangles of arbitrary complexity are allowed. Let \(D_n\) denote
the cyclic lift in the [annular theorem](jones-periodic-annulus.md).

**Theorem (paper proof).** Suppose \(D_n\) is a knot and
\(n\ge4\). The following are equivalent.

1. \(V_{D_n}=1\).
2. The two normalized bracket matrices of one copy have
   characteristic polynomials \(X\) and \(X(X-1)\).
3. Every positive lift is a knot with annular bracket equal
   to the core circle.

In particular the Jones polynomial of **one** lift determines
whether all lifts have trivial annular bracket in this range.
A noncore example in the second condition would disprove
unknot detection by the [periodic disk argument](jones-periodic-traces.md#repeated-tangles-and-annular-jones-detection).
This theorem does not prove that the base is a core.
The [prime weight proof](jones-periodic-three-weight.md) covers the
whole range uniformly. Only periods two and three remain.
For **all** periods greater than one the separate
[determinant calculation](jones-periodic-three-determinant.md)
forces vanishing of the scalar at \(-1\) and a single-copy
order bound on the period.

## The equation over the Jones variable

Suppose \(n>1\) and \(V_{D_n}=1\). The absolute winding must
be one. The other possibility, three, fails the
[winding congruence](jones-periodic-annulus.md) for any prime
divisor of \(n\). Thus every \(D_k\) is a knot. With the
[annular matrix convention](jones-periodic-traces.md#the-annular-trace)
let \(a\) be the one-dimensional block and \(b,c\) the trace
and determinant of the two-dimensional block with eigenvalues
\(u,v\). All of \(a,b,c\) belong to \(\mathbb Z[t^{\pm1}]\),
where \(t=A^{-4}\). In fact
\[
 P_{D_k}(A,z)=(z^3-2z)a^k+z(u^k+v^k).
\]
Use the annular degree rule on \(k=1,2\), and
\(2c=b^2-u^2-v^2\), with integrality in the original variable
\(A\). Evaluating at \(A=1\) gives
\[
                    a(1)=c(1)=0,\qquad b(1)=1.
\]
Write \(S=t+t^{-1}\). The Jones-one equation is
\[
                         Sa^n+u^n+v^n=1.                          \tag{1}
\]
Conversely \(a=c=0,\ b=1\) gives the core bracket by the
annular expansion and forces winding one by specialization,
so it remains to deduce these three values.

The [scalar theorem](jones-periodic-three-weight.md#scalar-theorem)
applies directly to (1) at every \(n\ge4\). The independent proofs
below cover multiples of four and \(n\ge8\). The final restrictions
on five and seven record what the earlier method alone gives.

## The scalar vanishes at periods divisible by four

At 0 or infinity measure growth by minus the order, in the
base coordinate. The largest growth \(U\) of the two eigenvalues
is in \(\tfrac12\mathbb Z\) and equals
\(\max(\deg b,\tfrac12\deg c)\), using local growth as degree
and ignoring an identically zero term. This follows by the
quadratic equation or by comparing sum and product.
When both eigenvalues have this growth, the ratio of their
leading coefficients lies in a number field of degree at most
two, by their common quadratic equation. For \(4\mid n\)
its \(n\)-th power cannot be \(-1\), since that would give a
root of unity of order divisible by eight. Hence \(u^n+v^n\)
has growth \(nU\).

If \(a\ne0\) there is an end where \(A_0=\deg a\ge0\).
Equation (1) would require \(nU=nA_0+1\), impossible for
\(n>2\). Thus \(a=0\). At these periods \(nU=0\) at both
ends. Now \(b,c\) are bounded at both ends and therefore
constant, giving the conclusion.

## A Wronskian bound for all other periods

Suppose \(a\ne0\) and \(n\ge3\). Then \(c\ne0\), since otherwise
one eigenvalue is zero and the same comparison with \(n\deg b\)
at a growing end is impossible. The discriminant
\(\Delta=b^2-4c\) is nonzero at 1. Put
\[
        U_1=u^n,\qquad V_1=v^n,\qquad H=Sa^n,\qquad
        \partial=t\,d/dt,\qquad
        Z=\partial U_1\partial^2 V_1-\partial V_1\partial^2 U_1 .
\]
Then \(Z^2\) is rational by symmetry. It is nonzero. Otherwise
\(1,U_1,V_1\) are dependent over constants, by dividing the
derivatives or taking a Wronskian. Choose \(u(1)=1,\ v(1)=0\).
Since \(V_1\) is nonconstant the dependence says
\(U_1=1+hV_1\) for a constant \(h\). This would give
\(S=-(1+h)(v/a)^n\), impossible since \(S\) has simple zeros
and \(v/a\) has orders in \(\tfrac12\mathbb Z\).

For each end \(i=0,\infty\), write \(A_i,C_i,U_i^*\) for the
growth of \(a,c\) and the larger growth of \(u,v\) respectively.
Set \(A_*=\sum A_i,\ C_*=\sum C_i,\ D_*=\sum U_i^*\).
The first two sums are Laurent spans. At an end,
\(u^n+v^n=1-H\) has growth \(\max(0,nA_i+1)\), since these
arguments cannot tie. Thus
\[
   U_i^*\ge A_i+\tfrac12,\qquad
   D_*\ge A_*+1,\qquad C_*\le2D_*,\qquad
                     \operatorname{span}\Delta\le2D_* .           \tag{2}
\]
For \(A_i\ge0\) the first inequality uses the half-integral
growth, and for \(A_i<0\) it uses \(U_i^*\ge0\).

By (1) the two columns in \(Z\) can be replaced, up to sign,
by any two of \(U_1,V_1,H\). At either end keep the smaller
eigenvalue power and \(H\). The Euler derivative cannot increase
growth there, so
\[
            \sum_{i=0,\infty} -\operatorname{ord}_i Z
              \ \le\ n(C_*-D_*+A_*)+2 .                           \tag{3}
\]

At a finite nonzero point write \(a',c',d'\) for the orders of
\(a,c,\Delta\), all nonnegative. We claim
\[
            \operatorname{ord} Z \ \ge\
                 (n-2)(a'+c')-\tfrac32 d',                         \tag{4}
\]
with a gain of at least one at \(t=1\).

* If the roots are distinct there, they are analytic. When
  \(c'>0\), one has order \(c'\), and we use its power and \(H\).
  When \(c'=0\), use either power and \(H\). An analytic column
  with vanishing order at least \(nm\) loses at most two and
  contributes at least \((n-2)m\), also for \(m=0\). If both
  \(a',c'>0\) the total loss is at most three, giving the gain
  at 1.
* If the roots coincide and vanish then \(a'=0\) by (1).
  Using both eigenvalue columns gives order at least \(nc'-3\),
  enough since \(c',d'\ge1\).
* If the roots coincide and are nonzero then \(c'=0\).
  Use one eigenvalue column and \(H\). The first and second
  derivatives of the eigenvalue power have orders at least
  \(-1/2,-3/2\) by its expansion in a square root of the local
  coordinate. For \(a'=0\) the other column is analytic. For
  \(a'>0\) the two products each have order at least
  \(na'-5/2\). Both bounds give (4).

The orders of \(Z\) sum to zero since those of \(Z^2\) do.
Combining (2)–(4) yields
\[
 \begin{split}
      (n-2)(A_*+C_*)-3D_*+1
             &\le n(C_*-D_*+A_*)+2,\\
      nD_*   &\le 2(A_*+C_*)+3D_*+1\le 9D_*-1 .
 \end{split}
\]
In particular \(n<9\). If both eigenvalues are rational functions,
the term \(-3d'/2\) in (4) can be dropped. Indeed the columns
are analytic, and when both eigenvalues vanish then \(c'\ge2\).
In this case \(nD_*\le6D_*-1\), so \(n<6\).

## When the scalar is zero

If \(a=0\) then \(u^n+v^n=1\). For \(n\ge3\) divisible by four
the earlier argument applies. Otherwise \(n\ge3\) has an odd
prime divisor \(p\). Set
\[
           b_0=u^{n/p}+v^{n/p},\qquad c_0=c^{n/p}.
\]
These are integral Laurent polynomials by the quadratic recurrence.
The polynomial for the sum of the \(p\)-th powers in \(b_0,c_0\)
is divisible by \(b_0\) and reduces to \(b_0^p\) modulo \(p\).
Thus \(b_0\) is a unit with \(b_0\equiv1\bmod p\), forcing
\(b_0=1\). The equation in \(c_0\) is now a nonconstant polynomial
over the integers, since its linear coefficient is \(-p\)
by the recurrence. So \(c_0\) is constant and is zero by its
value at 1. This gives \(c=0\), then \(b^n=1\) and \(b=1\).
This completes the proof.

## Further restrictions at periods five and seven

Suppose \(n=p=5\) or \(7\) and \(a\ne0\). Then
\[
         a\equiv c\equiv0,\qquad b\equiv1\pmod p,\qquad
                  b\ \text{is not a Laurent monomial}.            \tag{5}
\]
For \(p=7\) the quadratic must also be irreducible, by the
rational-function improvement above.

Indeed (1) modulo \(p\) reads \(Sa^p+b^p=1\), so exponents
modulo \(p\) give the assertions on \(a,b\). Since \(b^p\equiv1\)
modulo \(p^2\), divide the remaining equation by \(p\) and
reduce modulo \(p\). With \(b=1\) the sum of the two eigenvalue
powers is
\[
                1-pc(1-c)^j,\qquad j=(p-3)/2,
\]
by the recurrence, so \(c(1-c)^j\equiv0\). At \(t=1\) we have
\(c(1)=0\), hence \(c\equiv0\).

If \(b\) were a monomial it would be one, and we would have
\(Sa^p=pc(1-c)^j\). Let \(C\) be the Laurent span of \(c\)
and \(H_0\) the sum of its pole orders at the two ends.
Here \(H_0>0\) because \(c(1)=0,\ c\ne0\).
At a finite end value \(c\) cannot be 1 since its coefficients
are multiples of \(p\). The same holds at the two zeros of \(S\)
since \(c(\pm i)\in p\mathbb Z[i]\). Thus \(1-c\) has \(H_0\)
zeros with multiplicity off the ends, all of orders divisible
by \(p\), so \(p\mid H_0\). The distinct zeros of \(c\) off
the ends number at most \(C/p+2\), since only the two zeros
of \(S\) can be exceptional. The Euler derivative of \(c\)
has span at most \(C\), and at each zero of either \(c\) or
\(1-c\) loses just one order. Hence
\[
       C\ \ge\ C+H_0-(C/p+2)-H_0/p,
       \qquad H_0\le 2H_0/p+2 ,
\]
where \(C\le H_0\). This contradicts \(H_0\ge p\), proving (5).

## Testing one tangle

The [checker](../scripts/jones-periodic-three.py) takes an initial
crossingless matching and signed boundary twists on its six ends,
read from the starting matching outwards. Number the ends clockwise
starting at top left. For instance,

```sh
python3 -S scripts/jones-periodic-three.py --start through -2 -3 1 2
python3 -S scripts/jones-periodic-three.py --start through 1 -2 3 4 5 1
python3 -S scripts/jones-periodic-three.py --self-test
```

It returns all \(n>1\) yielding **knots with Jones polynomial one**
using the theorem above, the determinant test, and the quadratic
trace recurrence at two and three. The polynomials are given by
exponent-coefficient maps in \(t\). The first example passes for
every period by the side-crossing cancellation. The second fails
already at \(a(-1)=-2\). The [rational side theorem](jones-periodic-rational-side.md)
gives an actual unknot conclusion for one family. The checker
decides triviality for **all its inputs** by a
[face subgroup rank test](jones-periodic-face-rank.md), with
a commutator shortcut for [four moving ends](jones-periodic-four-ends.md).
