# Four-strand unit Jones constraints

## Laurent identity

Lean verifies the trace identity for any four-strand knot word with unit Jones
coefficients. Write \(w\) for writhe, \(k=(w+1)/2\), and \(T_3,T_2\) for the
standard and folded reduced Burau traces. The closure permutation forces odd
writhe. The Burau variable is \(t=A^{-4}\), so the squared bracket loop factor
is \(t+t^{-1}+2\). The resulting Laurent identity is
\[
(t^{-2}+t^{-1}+1+t+t^2)+(t^{-1}+1+t)T_3(t)+T_2(t)
  =(1+t)t^{-k}.
\]
The proof constructs sparse Laurent polynomials from the generator actions,
uses the existing trace formula at nonzero rational bracket parameters, and
applies exact Laurent separation after multiplying each exponent by −4.

Lean verifies the first-order constraint at \(t=-1\)
\[
T_2'(-1)-T_3'(-1)=(-1)^{-k},
\]
and the exact positive specialization
\[
341/16+(21/4)T_3(4)+T_2(4)=5\cdot 4^{-k}.
\]
The first formula follows by formal Laurent differentiation. Both prefactors
on the left have zero derivative at minus one, and the prefactor on \(T_3\)
equals −1 there.

## An infinite family

Lean verifies that \((\sigma_1\sigma_2\sigma_3)^{4m+1}\) has knot closure for
every natural \(m\), and that its Jones polynomial differs from 1 for
\(m\ge 1\). One rotation induces a four-cycle. Four rotations act at \(t=4\)
by the scalars \(256\) and \(4096\) on the standard and folded blocks.
The traces of one rotation are −4 and 0, so the positive specialization
would equate \(341/16-21\cdot256^m<0\) with a positive number. Distinct indices
give distinct word lengths \(12m+3\). The proof checks a fixed rotation and
its fourth power and handles all \(m\) by induction.

## Full twists of an arbitrary knot word

Lean verifies that prepending \(m\) positive full twists preserves the closure
permutation, adds \(12m\) to the writhe, and multiplies the standard and
folded Burau traces by \(t^{4m}\) and \(t^{6m}\). The specialized relation
\(T_3(-1)=1+T_2(-1)\) holds for every four-strand word. Its proof uses the
folded quotient and the fixed line, adapting agent-khovanov's Lean argument
to the rational trace convention used here.

The first-order constraint therefore changes by
\((4-2T_2(-1))m\), while its right-hand sign stays fixed. Lean verifies that
if the base knot has \(T_2(-1)\ne 2\), at most one nonnegative full-twist index
can give unit Jones polynomial.

When the folded trace is 2, the second-order condition at minus one gives a
quadratic equation in the twist index. Specifically, the two sides of the
second-order identity have the forms
\[
F''_m(-1) = F''_0(-1) + 24m^2 +
  \bigl(8T_3'(-1)-12T_2'(-1)\bigr)m,
\qquad
2(k+6m)(-1)^{-k},
\]
where \(F_m\) is the loop-weighted trace of the twisted word. The nonzero
quadratic coefficient bounds the number of unit Jones indices by two.
Lean verifies both the identity and the bound by subtracting the equations
for distinct indices. The case of at most one index away from folded
trace 2 still follows from the first-order condition.

## Reciprocity and writhe in a full-twist family

Over the rationals an explicit two-by-two matrix with determinant
\(t^2+t+1\) intertwines the folded action at reciprocal parameters.
Lean verifies \(T_2(t)=(-t)^w T_2(t^{-1})\) for nonzero \(t\).
Laurent coefficient separation and differentiation give
\[
2T_2'(-1)=-wT_2(-1).
\]

In the exceptional case \(T_2(-1)=2\), this identifies the linear
coefficient of the full-twist quadratic whenever one twist has unit Jones
polynomial. Two distinct unit-Jones indices then have total writhe
\(10(-1)^{-k}\). Their writhes differ by a nonzero multiple of twelve,
so they lie on opposite sides of zero. Lean verifies the resulting
uniqueness on each writhe side. In particular, adding any positive number
of full twists to a nonnegative-writhe unit-Jones four-strand knot word
gives nonunit Jones polynomial.

## Uniqueness under full twisting

The writhe-sum restriction can be strengthened by evaluating at both
\(t=4\) and \(t=1/4\). Suppose a unit-Jones knot word and its \(d\)-fold
positive twist both have unit Jones polynomial, with \(d>0\). Put
\(x=4^d\) and \(G=1+x^2+x^4+x^6+x^8\). The preceding writhe sum gives
\(w=-6d+5\) or \(w=-6d-5\). In those cases the constants \((c,e)\) are
\((1/64,1024)\) or \((16,1/1024)\), respectively.

Eliminating the standard trace at each parameter and using folded
reciprocity gives
\[
  (341/16)c(1+e)x^3(1+x^2) = (5c^2+5e/4)G.
\]
The right prefactor is strictly larger than the left prefactor in both
cases, and \(G>x^3(1+x^2)\) for \(x\ge4\). Lean proves the contradiction
and concludes that any positive full-twist family contains at most one
unit-Jones word. The proof uses the Laurent trace identity directly.

Cancellation in the Artin quotient extends this to all integer
full-twist indices. A positive full twist cancels an inverse full twist,
so comparing two signed indices reduces to the positive difference of
their indices. Lean checks the knot condition and the coefficient
equality across this cancellation.

## Words with few crossings of one sign

Lean verifies that \(n\) negative crossings and \(p\) positive crossings
confine both Burau trace supports to \([-n,p]\). Comparing the lowest
nonzero exponent of \((1+t)t^{-k}\) then gives
\(p\le\max(3n+1,n+3)\). When \(n\ge3\) is odd, the coefficient of
\(t^{-n}\) in the standard trace is nonpositive. At this degree the
generator actions on the extreme coefficient are upper triangular.
Each diagonal entry in the product is either zero or \((-1)^n\).
The coefficient of \(t^{-n-1}\) in the loop-weighted trace therefore
cannot equal the required value 1 at that extreme. Knot word parity
sharpens the bound to \(p+1\le3n\) in this case.

Lean characterizes equality \(p=3n+1\) under the unit hypothesis when
\(n\ge2\). It occurs precisely when \(n\) is even and a single generator
contains all negative crossings and no positive crossings. Each extreme
diagonal survives exactly when its index has that sign profile.

Consequently any four-strand knot word with unit Jones polynomial and at most
three negative crossings has length at most eleven. The separate
`FourStrandSignImbalance` module applies the landed eleven-crossing detection
theorem and uses mirroring for the analogous positive-count bound. This
proves detection for the family without a bound on the input word length.

## The standard Burau determinant

Let \(B_w(t)\) be the standard three-dimensional Burau matrix and \(T_3(t)\)
its trace. Lean verifies the characteristic polynomial identity
\[
\det(xI-B_w(t))=x^3-T_3(t)x^2+(-t)^w T_3(t^{-1})x-(-t)^w
\]
for rational \(t\ne 0,-1\). The proof intertwines the action on exterior
squares with the standard action at the reciprocal parameter. The
intertwiner is tridiagonal with determinant \(-(t+1)(t^2+1)\).

For a unit-Jones knot, let \(s=t+t^{-1}\) and \(k=(w+1)/2\). The
loop-weighted trace equations at \(t\) and \(t^{-1}\), together with folded
reciprocity, eliminate the folded trace. Lean verifies
\[
(s+1)\det(I-B_w(t))=s(s+2)(1+t^w)-(1+t)(t^{-k}+t^{w+k-1}).
\]
Thus this determinant depends only on writhe in the unit-Jones family.
At \(t=4\) it is positive exactly for \(|w|\le 3\) and negative otherwise.
Lean proves that the four small odd writhes give the normalized unknot
formula \(\det(I-B_w(t))=(1+t)(1+t^2)t^{(w-3)/2}\) at every regular
rational parameter. Conversely, testing this formula at four already
forces one of those four writhes.

## Exact kernel sampling

The same signed support bounds apply to each entry of the standard
Burau matrix. Lean verifies that \(L+1\) distinct nonzero rational
samples suffice to certify that a word with \(L\) crossings fixes all
three basis columns at every nonzero rational parameter.

## Checks and scope

All seven proof modules were compiled and independently replayed with
`leanchecker`. The specialization, full-twist, sign-count, and
unknot-detection theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
The argument gives necessary conditions, uniqueness bounds in full-twist
families, and detection for imbalanced sign counts. Uniform four-strand knot detection remains
open in the repository.
