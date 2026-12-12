# A divisibility obstruction for four-braid exchange moves

Let \(a,b,c\) be the three positive generators in order. Consider
\[
                        g c h c^{-1},\qquad g,h\in\langle a,b\rangle .
\]
There is no bound on either three-braid. Use the integral matrices
\[
       a\mapsto\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
       b\mapsto\begin{pmatrix}1&0\\-1&1\end{pmatrix}
\]
and write \(-\lambda,-\mu\) for the lower left entries for \(g,h\).

**Theorem (paper proof).** Suppose the closure is a knot with Jones
polynomial one. The two integers are odd and coprime. If either has
absolute value one, the knot is trivial. For any bound on the smaller
absolute value, the other cases reduce effectively to finitely many
knot diagrams. In particular one need not bound the number of central
twists, or even the determinant of the other piece, in advance.

The [extreme coefficient argument](four-strand-exchange-detection.md)
uses this obstruction to prove detection for **all** these exchange
braids, with no bound on either piece.

The [Lean proof](../Proofs/FourStrandExchangeObstruction.lean)
of (1) and (4) uses only two derivatives of the original trace.
The reciprocal form below also gives a way to reconstruct the partner
Laurent polynomial. Write \(e_g,e_h\) for exponent sums,
\(w=e_g+e_h\) and \(\tau_g,\tau_h\) for the integral matrix traces.
By the [writhe bound](four-strand-unitary-obstruction.md), we can take
\(w=1,3,5\) after mirroring. Cyclically permute to swap the two pieces
after a mirror. Define
\[
\begin{split}
 \eta_g&=e_g\lambda+\tau_g-2-\lambda^2,\\
 \Phi_1(u)&=(u-1)^2(u+1),\\
 \Phi_3(u)&=(u-1)^3,\\
 \Phi_5(u)&=(u+1)(u^2-6u+1).
\end{split}
\]
Then
\[
                    \boxed{(\mu-\lambda)\eta_g=\Phi_w(\lambda)}.       \tag{1}
\]
The same equation holds with the pieces exchanged. Both \(\lambda\)
and \(\eta_g\) are unchanged by arbitrary powers of \(a\) on either
side of \(g\).

## What is checked in Lean

[FourStrandExchangeTrace](../Proofs/FourStrandExchangeTrace.lean)
proves the exchange pairing directly from the two Burau traces over
an arbitrary commutative ring with invertible \(t\). No division by
\(1+t\) occurs. Thus one may substitute \(t=-\exp(x+y)\) with
\(x^2=y^2=0\) over the integers. The mixed coefficient \(xy\) gives
the second derivative, without a factorial denominator.

In the namespace `Jones.TL₄.Exchange`, `unitJones_equations`
starts from the challenge's knot and coefficient predicates for
`word g h`. With \(\sigma=(-1)^{(1-w)/2}\) it gives (4) and
\[
        \tau_g+\tau_h=4+w\sigma+e_g\mu+e_h\lambda-\lambda\mu.
\]
The key simplification is that for either piece the first derivative
of its two-dimensional matrix at \(t=-\exp z,\ z=0\) satisfies
\(2M'=eM+HM-MH\), with \(H\) having rows \((0,1),(-1,1)\).
It suffices to check this on the four letters and apply the product
rule. Second derivatives of the pieces drop out of the pairing.
Eliminating \(\tau_h\) gives `unitJones_cubic` for **every** writhe
of a knot closure, with
\[
                  \Phi_w(u)=u^3-wu^2-w\sigma u+\sigma.
\]
The formal result needs no prior writhe bound. The tangle reductions,
finite reconstruction and unrestricted detection use paper arguments.

## The two tangles

Write \(F_g\) for the tangle obtained by joining the third bottom end
of \(g\) to its third top end on the right. The closed four-braid is
the ordinary two-strand closure of \(F_g F_h\). Indeed, close the
fourth strand first in \(c h c^{-1}\). The strand bypassing \(h\) is
over at both crossings with its returning third strand (under at
both for the opposite exchange). Pull the bypass off to the right,
leaving \(F_h\) and a straight strand. Closing that strand around
\(g\) gives the assertion. This also explains why the sign choice
in the exchange does not affect the closure.

Neither permutation can fix position three, which would produce a
separate component. Modulo two the two integral generators act on
the three nonzero columns as transpositions, with the first generator
fixing \((1,0)^t\). This proves oddness of both lower left entries.

Inserting powers of \(a\) before and after the two pieces leaves, by
cyclicity, just \(F_g a^i F_h a^j\) to close. For a fixed sum \(i+j\)
only the parity of \(i\) matters. A full two-strand twist slides across
a two-string tangle by turning its ball through a full revolution
around the vertical axis. This produces inverse twists at the two
ends. We retain both choices of parity.

## A reciprocal equation

Use \(t=A^{-4},\ y=-t,\ d=1-y,\ r=y+y^{-1},\ p=r-1\).
Thus the bracket loop value is \(\delta=-A^2d\) and
\(\delta^2=1-p\). A bar inverts \(y\). Let \(M=M_g\) be the product
of the reduced Burau matrices
\[
       a\mapsto\begin{pmatrix}y&1\\0&1\end{pmatrix},\qquad
       b\mapsto\begin{pmatrix}1&0\\-y&y\end{pmatrix}.
\]
Define
\[
 R_g=dM_{11}-M_{21},\qquad D_g=M_{21}+dM_{22},\qquad
 L_g=(rd-D_g)/p .
\]
The basis \((1,0)^t,(1,d)^t\) is orthogonal for the invariant Hermitian
form with rows \((1,-1/d),(y/d,1)\), as a check on the two generators
shows. The diagonal entries of \(M\) in this basis are \(R_g/d,D_g/d\).
Taking the inverse and using determinant \(y^{e_g}\) gives
\[
     R_g=-y^{e_g+1}\overline{D_g},\qquad
     D_g-y^{e_g+1}\overline{D_g}=d\,\operatorname{tr}M_g.                \tag{2}
\]
The second diagonal entry is unchanged by multiplying on the left
or right by powers of \(a\).

Remove \(A^{e_g}\) from the bracket of \(F_g\). Its two eigenvalues
in the two-strand Temperley–Lieb algebra, on \(P=E_1/\delta\) and
\(I-P\) respectively, are \(-A^2 R_g,-A^2 L_g\).
Here \(E_1\) is the cap and cup. To see this, normalize closure traces
to give one for one circle. The two trace weights are \(1/\delta\)
and \(-p/\delta\). Closing the partial trace gives the
[three-strand trace](three-strand-automatic-detection.md)
\(-r+\operatorname{tr}M_g\). Inserting \(P\) before closing instead
gives \(R_g/d\), since \(P\) is the identity minus the normalized
positive crossing at \(a\), divided by \(d\). It kills the scalar
block and projects onto the first basis vector above. These two
evaluations give the claimed eigenvalues.

Multiplying and restoring the writhe normalization
\((-1)^w A^{-2w}\) now makes unit Jones equivalent to
\[
    R_g R_h-p L_g L_h=d\,t^{(1-w)/2}.                                  \tag{3}
\]
At first order in \(d\), use \(p=1+O(d^2)\) and
\(R_g-L_g=d(\tau_g-2)+O(d^2)\). Hence
\[
       \mu(\tau_g-2)+\lambda(\tau_h-2)=(-1)^{(1-w)/2},                 \tag{4}
\]
proving coprimality.

Set \(X=(1+dD_g/y)/p\) and define \(Y\) from \(h\) in the same way.
These are integral Laurent polynomials. Modulo \(p\) both matrices
fix \((1,d)^t\), so \(D_g\equiv d\) and \(1+d^2/y=p\).
In particular
\[
 D_g=y(pX-1)/d,\quad L_g=y(p-X)/d,\quad
 R_g=y^{e_g+1}(p\bar X-1)/d.
\]
Put \(K=XY+y^w(\bar X+\bar Y)\). Equation (3) becomes
\[
     p^2 y^w\bar K-pK=d^3 t^{(1-w)/2}/y^2-y^w+p^3.
\]
Together with its reciprocal this determines \(K\) uniquely over
\(\mathbb Q(y)\), since the determinant is \(p^2-p^4\).
Direct substitution gives
\[
 \begin{array}{c|l}
 w & K=C_w\\\hline
 1 & y^2+2\\
 3 & 3y^2\\
 5 & y^7-2y^5+3y^4+2y^3-y^2-2y+1+y^{-1}.
 \end{array}                                                          \tag{5}
\]

## The integer obstruction

At \(y=\exp z\), write \(X=1+\lambda z+\alpha z^2+O(z^3)\).
Indeed \(D_g(1)=-\lambda\), and (2) gives
\(2D_g'(1)=-(e_g+1)\lambda-\tau_g\). Thus
\[
        2\alpha-\lambda^2=-\lambda-2D_g'(1)-2-\lambda^2=\eta_g .
\]
This is also the coefficient of \(z^2\) in \(X\bar X\). Write
\(\mu,\beta\) for the corresponding coefficients of \(Y\).
The coefficients of \(z^2,z^3\) in \(K\) are
\[
\begin{aligned}
 c_2&=2(\alpha+\beta)+\lambda\mu-w(\lambda+\mu)+w^2,\\
 c_3&=\lambda\beta+\mu\alpha+w(\alpha+\beta)
          -w^2(\lambda+\mu)/2+w^3/3 .
\end{aligned}
\]
The two unknown cubic terms cancel. By (5) the pairs are
\((2,4/3),(6,4),(30,164/3)\) in order. Subtract
\((\lambda+w)c_2\) from \(2c_3\) and collect terms to obtain (1).
We also have
\[
 \eta_g+\eta_h=c_2-w^2+w(\lambda+\mu)-(\lambda^2+\lambda\mu+\mu^2).
                                                                         \tag{6}
\]

## When one absolute value is one

Suppose \(|\lambda|=1\). Put \(Z=(ab)^3\). Then
\(g=a^i Z^m b a^j\) for some integers \(i,j,m\). Indeed at \(y=1\)
upper shears on the left and right can match both diagonal entries
when the lower left entry is a unit. The determinant fixes the last
entry. The [projective quotient](four-strand-unitary-obstruction.md)
has kernel generated by \(Z\), acting by \(-y^3 I\). Consequently
\[
  D_g=(-1)^{m+1}y^{3m+2},\qquad \lambda=(-1)^m,\qquad
  \eta_g=(6m+3)\lambda-3\in12\mathbb Z .
\]
The right hand side of (1) is zero or \(-8\), hence must vanish.

If \(\eta_g=0\) then \(m=0,-1\). Since \(Z=a^2 b a^2 b\), we have
\(Z^{-1}b=a^{-2}b^{-1}a^{-2}\). In either case the one crossing
involving strand three becomes a curl in \(F_g\). Removing it leaves
a two-strand braid. Closing against \(F_h\) gives a three-braid closure,
so [three-strand detection](three-strand-automatic-detection.md) applies.

Otherwise (1) gives \(\mu=\lambda\), and \(h\) has the same description
with index \(m'\). For \(\lambda=-1\) the possible writhes are \(1,5\).
Equation (6) gives \(-4,-8\) respectively, impossible modulo twelve.
For \(\lambda=1\) the possibilities are \(1,3\) and (6) gives
\(m'=-m\) with both even. Now \(D_gD_h=y^4\), so by (2) the product
\(R_gR_h\) in (3) is independent of \(m\). But
\[
       p^2 L_gL_h=(rd)^2+rd\,y^2(y^{3m}+y^{-3m})+y^4 .
\]
At \(m=0\) we have \(X=Y=y\), satisfying (5) for both writhes.
Comparing (3) with this case forces \(m=0\). This finishes detection.

## Finite reconstruction

Fix the signed \(\lambda\) with \(|\lambda|\ge3\). Now
\(\Phi_w(\lambda)\ne0\). For each signed divisor \(\eta_g\), (1)
determines \(\mu\), and (6) then determines \(\eta_h\). Discard
cases violating oddness or coprimality.

For each invertible residue modulo \(|\lambda|\) choose an integral
unimodular matrix with that top left entry and lower left entry
\(-\lambda\), and lift by the Euclidean algorithm to a braid \(g_0\).
These choices account for all possibilities up to
\(a^i Z^{2m} g_0 a^j\). Indeed a left shear matches the first column
and then a right shear matches the second. The kernel in the integral
group is generated by \(Z^2\). The value of \(\eta_g\) is
\(\eta_{g_0}+12m\lambda\), so at most one \(m\) works per residue.
Do the same for \(h\). Alternatively \(\eta_g\ne0\) ensures
\(X\bar X\ne1\), so before lifting \(h\) one may solve (5) directly
for its required polynomial
\[
      Y=\frac{\bar X C_w-y^w\bar X^2-y^w\bar C_w+X}{X\bar X-1}.
\]
For each pair of representatives the remaining powers of \(a\)
have sum fixed by \(w\). The two parity choices described above
finish the finite reduction.
