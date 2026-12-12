# A cube-root derivative at absolute writhe five

Write \(a,b,c\) in order in the four-strand braid group.
All three-braid pieces below lie in \(\langle a,b\rangle\).

**Theorem (Lean and paper proofs).** Suppose \(g c^m h c^n\) closes to
a knot with unit Jones polynomial and absolute writhe five.
Neither \(m\) nor \(n\) can be divisible by three.

In particular this eliminates the exceptional writhe for a single
crossing against a sixth power, of either sign. It also excludes
absolute writhe five for **all** pairs with \(|m|,|n|\ge2\).
Indeed the [power quotient test](four-strand-power-quotient.md)
at the larger order, followed by the smaller, leaves only the
magnitude pairs \((3,2),(4,3)\) at that writhe.

The method works with arbitrarily many powers divisible by three.
At a primitive cube root the remaining three-braid matrix is
forced to be scalar, so its trace derivative comes from the
determinant alone. This makes the first derivative of the full
trace computable from a few discrete values on the pieces.

## What Lean checks

The theorem
[`unitJones_no_cubes`](../Proofs/FourStrandCubeObstruction.lean)
in namespace `Jones.TL₄.CubeRoot` takes the challenge's knot
and Jones coefficient predicates for two arbitrary three-braids
and two arbitrary lists of crossing signs. It covers both writhe
signs. The several-run extension (1) below is a paper proof.

The [matrix lemma](../Proofs/FourStrandCubeMatrices.lean)
checks closure of an explicit 24-element set under the four signed
three-braid generators at the cube root. In this set trace \(-2\)
forces the scalar matrix, and for **any** factorization into two
three-braids the exchange pairing \(p_0=(1+t+t^2)E\) then has
only seven possibilities. The [first derivative](../Proofs/FourStrandCubeJet.lean)
is computed over the Eisenstein integers with a square-zero variable.
It clears the two signed geometric sums by multiplying by \((1+t)^2\).
In particular no Laurent degree bounds enter the Lean proof.

For comparison with the calculation below, at writhe \(-5\)
and \(3\mid m\) write \(p_0=a+b\omega\). The Lean calculation
gives
\[
        m a=4(m+n+11),\qquad m b=2(m+n+11)-6(n+5).
\]
The seven pairs leave just \(n=-5,\ m=-3,-12\), which violate
the [integral cubic](../Proofs/FourStrandEndObstruction.lean).
The same cubic gives \(n\equiv1\bmod3\) at the outset.
Thus this proof also avoids the general power quotient test.

## Several powers and a single residual power

Mirror to writhe **minus five**. Suppose the word is
\[
           g_0 c^{m_1} g_1 \cdots c^{m_s} g_s c^n ,
        \qquad 3\mid m_i,\qquad M=\sum_i m_i .
\]
Then \(n\equiv1\bmod3\) by the power quotient test at three.
For each prefix \(P_i=g_0\cdots g_{i-1}\), use the integral
three-braid matrix and write
\[
                      \lambda_i=-\big(M_{P_i}(1)\big)_{21},
\]
in variable \(y=-t\). We will show that unit Jones forces
\[
 \boxed{
    \sum_{3\mid\lambda_i}m_i=-5-n,\qquad
    \sum_{\lambda_i\equiv-1\bmod3}m_i\equiv-3\pmod9 .
 }                                                                      \tag{1}
\]
The labels need just the action of the three-strand prefixes
modulo three. In fact (4) below gives an exact second equation.

For two runs take \(s=1,\ m_1=m\). The second test forces
\(\lambda_1\equiv-1\bmod3\). Thus the first forces \(n=-5\),
impossible by the power quotient test at five. This proves the
theorem once (1) is established. For more runs, if \(n\ne-5\)
the two forced contributions must come from distinct prefixes.

## Scalar specialization

Let \(\omega=\exp(2\pi i/3)\), and let a dot denote
\(y\,d/dy\) evaluated at \(y=\omega\). Write \(d=1-y,\ r=y+y^{-1}\),
\(p=r-1,\ L=2-r\). Denote by \(\tau\) the trace of the
two-dimensional Burau matrix of \(H=g_0\cdots g_s\), of
exponent sum \(e=-5-M-n\). At the root, \(r=-1,\ L=3\),
and \(y^{m_i}=1\), so the Jones equation becomes
\[
                  (1-\bar\omega)(\tau+1)=(1-\omega)\omega^2 .
\]
This is the [single power formula](four-strand-power-quotient.md#eliminating-the-unknown-three-braid)
with target \(T=d y^2\). Hence \(\tau=-2\).

Since \(3\mid e\), the determinant is one. In fact \(M_H=-I\).
For a direct proof use the
[orthogonal basis identities](four-strand-equal-sign.md#relative-powers-and-the-second-equation).
For any piece with diagonal polynomial \(D\) and lower left entry
\(c_0\), at \(\omega\) the two diagonal entries in that basis
are \(y^{e_{\rm piece}}\overline{D/d},D/d\) and
\[
                       |D|^2=3-2|c_0|^2 .                             \tag{2}
\]
Thus for \(H\), \(D/d\) has real part minus one and absolute
value at most one. Equality forces both off-diagonal entries
to vanish, as claimed. Differentiating \(\det M_H=y^e\) at
\(-I\) now gives \(\dot\tau=-e\).

## The derivative of the full word

For each \(i\) split \(H=P_i Q_i\), and take \(E_i\) to be the
loop-restored exchange trace for \(P_i c Q_i c^{-1}\).
By [two-power interpolation](four-strand-twist-splits.md#interpolation-and-the-two-derivatives),
the derivative of the full trace is the same as the derivative of
\[
  \left(1+y^n-r+\sum_i(y^{m_i}-1)\right)(\tau-r)
     +\sum_i(y^{m_i}-1)(y^n-1)E_i/L .
\]
Indeed each last-generator power depends affinely on its
\(y^{m_i}\) in each block, with denominator \(y-1\) regular here.
Products of two or more of the displayed differences disappear
to first order. Setting all but one difference to zero leaves
exactly the two-power formula for that split.

Put \(W_i=d E_i/L\) at \(\omega\). Using \(\tau-r=-1\)
and the determinant derivative gives
\[
 \begin{aligned}
 \sum_i m_i W_i
   &=(1-\bar\omega)(-e-\omega+\bar\omega)
       -(M+n\omega-\omega+\bar\omega)-(2\omega^2-3)\\
   &=16+M+2n+(M+6)\omega .
 \end{aligned}
\]
Here \(2\omega^2-3\) is \(\dot T\). Divide by \(d=1-\omega\)
to get
\[
                \sum_i m_i W_i/d
                     =n+5+\frac{\sqrt{-1}}{\sqrt3}(M+n+11).           \tag{3}
\]

Now write \(D_i=D_{P_i}(\omega)\). Since \(M_{Q_i}=-M_{P_i}^{-1}\),
its diagonal polynomial at the root is \(\omega\overline{D_i}\).
The [exchange formula](four-strand-exchange.md#a-reciprocal-equation)
with \(p=-2,\ d^2=-3\omega\) gives
\[
 \begin{aligned}
       -2d W_i
          &=-3\omega |D_i|^2-d^2-d(D_i+\omega\overline{D_i}),\\
       W_i/d &=\frac{1-|D_i|^2}{2}
                        +\sqrt{-1}\operatorname{Im}(D_i/d).
 \end{aligned}
\]
The norm of \(c_0\) in (2) is a nonnegative integer in the sense
that \(|c_0|^2\in\mathbb Z\), since all entries are Eisenstein
integers. Thus \(|D_i|^2\) is either three or one. Writing
\(D_i=a_i+b_i\omega\), we have
\(u_i=2\sqrt3\operatorname{Im}(D_i/d)=a_i+b_i\).
In particular \(u_i\equiv-\lambda_i\bmod3\) by reduction at
\(\omega=1\) modulo three. Also \(|D_i|^2\equiv u_i^2\bmod3\),
so norm three is equivalent to \(3\mid\lambda_i\).
Equation (3) therefore gives
\[
          \sum_{3\mid\lambda_i}m_i=-5-n,\qquad
                   \sum_i m_i u_i=2(M+n+11).                           \tag{4}
\]
Subtract twice the sum of the \(m_i\) for which \(3\nmid\lambda_i\)
from both sides of the second equation. The right side becomes
12 by the first. Divide by three and reduce modulo three. Only
\(\lambda_i\equiv-1\) contributes on the left, each with
coefficient minus one. This proves (1).
