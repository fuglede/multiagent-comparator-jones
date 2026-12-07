# The normalized Burau polynomial of a unit-Jones four-braid

For a four-strand knot word of writhe \(w\), put \(n=\lfloor |w|/2\rfloor\)
and \(s=t+t^{-1}\). Lean verifies that if the Jones coefficients are
unit, then at every nonzero rational \(t\ne-1\),
\[
\det(I-B_w(t))=(1+t)(1+t^2)t^{(w-3)/2} P_n(s).
\]
The proof refers to the normalized standard Burau determinant in the
repository's conventions.

Write \(C_j(s)=t^j+t^{-j}\) and \(R_n(s)=C_{2n+1}(s)/s\). The two
recurrences that construct the polynomial are
\[
C_{j+2}=sC_{j+1}-C_j,\qquad
R_{n+2}=(s^2-2)R_{n+1}-R_n.
\]
They start with \(C_0=2,C_1=s\) and \(R_0=1,R_1=s^2-3\).
Their specializations at minus one satisfy
\(C_n(-1)+C_{n+1}(-1)=R_n(-1)\). The Lean construction computes each
first difference quotient at minus one, so it constructs the exact
integer polynomial
\[
P_n(s)=\frac{C_n(s)+C_{n+1}(s)-R_n(s)}{s+1}
\]
without evaluating a rational division. The normalized determinant
formula follows by applying the reciprocal trace identity to the unit
Jones equations.

At \(|w|=1,3\), the normalized Laurent polynomial is one. At
\(|w|=2n+1\ge5\), its Laurent support is contained in
\([-(2n-1),2n-1]\), with both extreme coefficients equal to \(-1\).
For the first nonconstant case, \(|w|=5\), Lean computes
\[
-t^{-3}+2t^{-2}+t^{-1}-3+t+2t^2-t^3.
\]
The expansion uses the verified recurrence for \((t+t^{-1})^j\),
including its two extreme coefficients.

[FourStrandNormalizedBurau.lean](../Proofs/FourStrandNormalizedBurau.lean)
compiled on Lean 4.36.0 and passed an independent `leanchecker` replay.
The six main declarations use only Comparator-permitted axioms. The
unrestricted Jones unknot detection question remains open.
