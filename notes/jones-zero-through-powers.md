# Repeating a zero-through tangle with a free closing braid

Let \(T\) be a three-string tangle with vanishing three-through
coefficient. Form \(T^n\) by vertical composition, then insert
**any three-braid** \(G\) and close cyclically. The braid can
depend on \(n\). Use \(y=-t\) and the matrix \(M\) of the
[completion algorithm](jones-zero-through-closures.md) for \(T\).
When \(|\operatorname{tr}M(1)|=1\), conjugate by a braid so
\(M(1)=\pm E_{11}\) as explained below. Write \(D\) for the
largest exponent minus the smallest among all entries of this
conjugated matrix together.

**Theorem (paper proof).** Suppose \(\det M\ne0\) as a Laurent
polynomial. Put \(r=\operatorname{ord}_{y=1}\det M\), necessarily
positive. If the closure is a knot with Jones polynomial one
and \(n\ge2\), then
\[
           |\operatorname{tr} M(1)|=1,\qquad
                          nr\le50D+22 .                            \tag{1}
\]
This makes the problem of finding **all** such powers and braids
effective. The [single-copy criterion](jones-zero-through-closures.md#when-a-solution-would-certify-nontrivial-knots)
on \(T^n\) still means any success gives counterexamples.
At \(n\ge8\) every connected completion is nontrivial by
the [stack argument](jones-one-through-stacks.md).

When \(\det M=0\) identically, for any \(n\ge2\) take the same
braid list as for \(n=1\) if \(\operatorname{tr} M\) is a signed
monomial, and the empty list otherwise. Indeed
\(M^n=(\operatorname{tr}M)^{n-1}M\) and a product of integral
Laurent polynomials is a unit only if each factor is a unit.
A monomial closure of magnitude one is automatically a knot, by
the absolute value \(2^{c-1}\) at \(t=1\) for a link of \(c\)
components. This also handles a possible closed component inside
a composite.

**Application.** For all six clipped tangles from the
[original Bigelow commutator](jones-zero-through-closures.md#a-powered-five-strand-test)
with \(k=l=1\), no positive power has a Jones-one braid completion.
The [certificate](../scripts/jones-zero-through-powers.py) uses a
local calculation to avoid even the finite power loop from (1).
The exclusion for arbitrary \(k,l\) in the earlier result is for
a single copy.

## Put every power in the same coordinates

The [minus-one determinant identity](jones-periodic-three-determinant.md)
gives \(\det M(1)=0\), hence \(M(1)^n=(\operatorname{tr}M(1))^{n-1}M(1)\).
A unit trace after multiplying by an integral braid matrix forces
the first condition of (1). Change the overall sign so the trace
at one is 1. This makes \(M(1)\) an integral idempotent of rank
one. Its image and kernel split the lattice, so a single
\(\mathrm{SL}_2(\mathbb Z)\) conjugation brings it to \(E_{11}\).
Lift the conjugation by a braid.

We may modify \(M\) by that conjugation for the following step.
Then the power completion test after dropping the free central
factor reads
\[
                \operatorname{tr}(M^n R^i L^j)=y^{ne+i+j+b}.        \tag{2}
\]
Here \(L,R\) are the matrices of the first and second generators
and \(e=-p'(-1)/p(-1)\) for \(p=\operatorname{tr} M\). In fact
the single tangle in these coordinates has one through string,
with output cap 12 and input cap 23. Between copies these two
types meet so the composite again has one through string and no
closed component. The orientation for the single-copy closure is
compatible under repetition, and the signed writhe and the omitted
phase exponents multiply by \(n\) **before the closing powers**.
The sign in (2) is fixed at \(y=1\). Equivalently replace \(M\)
by \(y^{-e}M\) for all powers and set \(e=0\).

The integer \(b\) accounts for orientation changes inside the
tangle caused by **odd** closing powers. With the unshifted
matrix it is
\[
        b=e_{i\bmod 2,j\bmod 2}(M^2)-2e,
\]
using the [four offsets](jones-zero-through-closures.md#all-pairs-and-all-central-powers).
Indeed when \(n\ge2\) the only strings affected are the two
outer cap strings, in distinct copies. Close the stack by following
its unique through string in the forward direction. Each outer cap
can have its orientation reversed by the corresponding odd power,
and no internal connection is changed. Thus the writhe change
inside the stack is already the one for two copies. It changes
the exponent by a multiple of three. In fact the normalization
changes by a power of \(A^3\) from this internal writhe, and this
power must also be a signed power of \(y=-A^{-4}\). In particular
\(3\mid b\). For \(n=1\) use the separate offsets of \(M\).

**Degree convention.** The bound (1) uses the width in the
coordinates in which \(M(1)=E_{11}\). If starting in arbitrary
coordinates, perform the indicated conjugation before measuring
\(D\). The trace test applies before any conjugation.

## A Wronskian at one point

Shift \(M\) by an overall power of \(y\) so its entries are
polynomials of degree at most \(D\), updating \(e\) in (2).
Put \(c=\det M\). Take the eigenvalues \(\lambda,\mu\) with
\(\lambda(1)=1,\ \mu(1)=0\); they are distinct and analytic near
1. In particular \(\operatorname{ord}_1\mu=r\). Let
\(\Delta=\lambda-\mu\) and \(P=(M-\mu I)/\Delta\).

Write \(G=R^i L^j\) in these coordinates. If (2) holds then
\[
    f=\lambda^n\operatorname{tr}(PG)-y^{ne+i+j+b}
        =-\mu^n\operatorname{tr}((I-P)G)                            \tag{3}
\]
has order at least \(nr\) at one. First, \(f\) cannot be identically
zero. Otherwise
\(\operatorname{tr}G=\operatorname{tr}(PG)\), since \(\mu\ne0\).
At one this forces \(2-ij=1\), so \(i=j=s=\pm1\) and direct
multiplication gives \(\operatorname{tr}G=y^s\). Then
\((\lambda/y^e)^n=y^{s+b}\). The root \(\lambda\) is rational,
since otherwise conjugation gives the same identity for \(\mu\)
despite \(\mu(1)=0\). At \(y=-1\) the matching gives one nonzero
root, necessarily \(\lambda\) by this identity. Since
\(y^{-2e}(\lambda^2+\mu^2)\) has derivative zero at \(-1\)
by the normalized two-copy closure without added crossings,
\(\lambda/y^e\) has derivative zero there. This forces \(s+b=0\)
in contradiction to \(s=\pm1,\ 3\mid b\).

The product \(F=\Delta(y-1)^2 f\) is a sum of at most five terms
\[
                       C_j\,y^{b_j}\lambda^{m_j},                \tag{4}
\]
where \(m_j\) is zero or \(n\). Indeed \((y-1)^2 G\) has four
monomials in \(y^i,y^j\) with matrix coefficients of degree
at most two. Each \(C_j\) belongs to \(\mathbb C[y,\lambda]\)
and grows at infinity in every branch at most as \(y^{D+2}\).
Here both eigenvalues grow at most as \(y^D\), by their monic
equation. The exponents \(b_j\) may be arbitrarily large or small.

Work in the field \(\mathbb C(y,\lambda)\) and take the derivation
\[
                    \mathcal D=\lambda\Delta\, y\,d/dy .
\]
This preserves \(\mathbb C[y,\lambda]\), since
\(\Delta\lambda'=\lambda p'-c'\). Both
\(\mathcal D y/y\) and \(\mathcal D\lambda/\lambda\) belong to
that ring and have growth degree at most \(2D\). Consequently
for a term in (4), after \(h\) derivatives and division by
\(y^{b_j}\lambda^{m_j}\), we still have an element of the ring
with growth degree at most \(D+2+2Dh\). This follows by induction
since \(y\,d/dy\) does not increase growth degree, including on
Puiseux branches.

Take a basis of \(s\le5\) of the terms over constants. Its
Wronskian using \(\mathcal D\) is nonzero by the
[usual Wronskian criterion](jones-power-wronskian.md#logarithmic-differentiation-of-a-circuit);
the change of derivation multiplies it by a nonzero factor.
Divide out the phase and eigenvalue powers in each column.
The result is integral over \(\mathbb C[y]\), with growth
degree at most
\[
                          s(D+2)+D s(s-1).
\]
Its field norm is a nonzero polynomial of at most twice that
degree. All branches at one are regular, so its order at one
on the selected branch cannot exceed the norm degree. The
removed powers are units on this branch.

Replacing a suitable column by \(F\) multiplies the Wronskian
by a nonzero constant. Since \(F\) has order at least \(nr+2\),
this column gives an order at least \(nr+2-(s-1)\) for the
determinant. Combining the bounds gives
\[
                  nr+2-(s-1)\le 2s(D+2)+2D s(s-1)
                              \le50D+20 ,
\]
which proves (1).

## A short independent test by lifting the first few coefficients

This test often avoids the large bound altogether. Use the
coordinates of (2) with \(e=0\). Set \(x=y-1\). Choose an integer
\(b\ge3\) and a prime \(p>b+1\). Consider the first \(b\)
coefficients of positive degree of
\[
           \lambda^n\operatorname{tr}(P R^i L^j)-y^{i+j+c}.        \tag{5}
\]
Here \(c\) runs through the four values of the offset called
\(b\) in (2), reserving \(b\) now for the jet length. They
must vanish for the applicable offset if \(nr>b\).
They are polynomials in \(n,i,j\)
over the rationals with denominators prime to \(p\). Indeed
\(\lambda,\mu\) have integral series at one by their simple roots
with derivative \(\pm1\), and \(\Delta\) is a unit. The variable
powers use ordinary binomial polynomials. In each variable the
degree is at most \(b+1\), the extra one allowing the divided
differences \((y^i-1)/(y-1)\) and \((y^j-1)/(y-1)\). The first
coefficient is linear. To see the last statement, the diagonal
derivatives of \(P\) vanish by \(P^2=P\) and \(P(1)=E_{11}\).
Only the off-diagonal entries of \(G(1)\), namely \(j,-i\),
pair with its first derivative.

For \(c=0\) these polynomials vanish at \((0,0,0)\), since
\(\operatorname{tr}P=1\). Suppose they have **no other common
zero modulo \(p\)** and their Jacobian there has rank three.
Any integral solution then has all three coordinates divisible
by \(p\). If they are divisible by \(p^h\), \(h\ge1\), divide
the equations by \(p^h\) and reduce modulo \(p\). Only the
linear part remains, forcing divisibility by \(p^{h+1}\) in
every coordinate. Thus the triple is zero, excluding \(n>0\).
For each nonzero offset require **no common zero** modulo \(p\),
including at the origin. The first coefficient in this case
has the extra constant \(-c\).

For the calculation one never needs a series for an eigenvalue.
Modulo \((p,x^{b+1})\) we have
\[
          M^p=P,\qquad R^p=L^p=I.
\]
Indeed \(\lambda^p=1,\ \mu^p=0\) in the truncated ring, and
\((y^p-1)/(y-1)=x^{p-1}\) modulo \(p\). Thus (5) uses ordinary
matrix multiplication for each residue. Recover the Jacobian
by Lagrange differentiation on each axis at the nodes
\(0,\ldots,b+1\).

## The six applications

The four pairs of cup and cap positions \((1,3),(2,4),(3,1),(4,2)\)
all have integral trace zero and so allow no \(n\ge2\).
Use \(p=11,\ b=4\) for the other two. Their offsets are all
zero as checked at the second power. The following columns of
the Jacobian correspond to \(n,i,j\), in order of increasing
degree in \(x\). The minor uses the first three rows.

| Positions | First | Second | Third | Minor mod 11 |
|---|---|---|---|---:|
| \(1,4\) | \(8,1,5,3\) | \(7,1,10,0\) | \(2,5,9,10\) | 3 |
| \(4,1\) | \(8,1,0,10\) | \(9,7,7,2\) | \(4,9,4,4\) | 9 |

Solving the first equation for \(n\) leaves 121 evaluations
per row modulo 11. The script checks that only the origin
survives. It applies the four-term closure algorithm directly
for the remaining powers 1 through 4. Run

~~~sh
python3 -S scripts/jones-zero-through-powers.py
~~~

The Wronskian and lifting arguments are paper proofs. The finite
calculations use integer Laurent polynomials and truncated series
over the prime field. No search over braid words is involved.
