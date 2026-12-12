# A folded trace bound from the second Alexander root

Assume a four-braid closes to a knot with Jones polynomial one and
writhe five. The [writhe bound](four-strand-unitary-obstruction.md)
leaves this as the only positive writhe for which the Alexander
polynomial could be nonconstant.

**Result (paper proof).** In the [folded normal form](four-strand-folded-signature.md#the-signature-fixes-the-center-up-to-two-choices)
\[
 g=Z^m a^{p_1}b^{-q_1}\cdots a^{p_j}b^{-q_j},
 \qquad Z=(ab)^3,\quad p_i,q_i>0,
\]
if \(m=3\), **some run has length at least 21**. This applies to
arbitrarily many runs. In particular with \(P=\sum p_i,Q=\sum q_i\)
we have \(Q=P+13\ge j+20\). Thus the span \(P+Q\) of the folded
trace is at least \(2j+27\ge33\), using the previous \(j\ge3\) bound.

The underlying trace inequality works for **both** remaining center
exponents \(m=2,3\). It uses the signature of a matrix on the space of
linear relations among crossings. This lets us transport information
between two angles even though the Burau form changes inertia in between.

## The two inequalities

Write \(t=e^{i\theta},\ 0\le\theta\le\pi\), and set
\[
 q=e^{i\theta/2},\quad v=2\sin(\theta/2),\quad r=q+q^{-1},
 \quad s=t+t^{-1}=2-v^2,\quad u=5\theta/2,\quad E=i e^{iu}.
\]
Write \(B\) for the standard three-dimensional Burau matrix, \(T\)
for its trace and \(U\) for the two-dimensional folded trace. Put
\[
 X=U/E,\qquad A(v)=3v+11v^3-3v^5,\qquad b(v)=A(v)-2(3-v^2).
\]
Here \(X\) is twice the normalized trace in the earlier arc test.
The [determinant identity](four-strand-unitary-obstruction.md#consequences-and-verification-boundary)
gives
\[
 \det(I-B)=rs e^{iu}\Delta,\qquad
 \Delta=1-(2-s)^2(2+s)=v^6-4v^4+1 .
\]
There are two simple roots \(v_1<v_2\) in \((0,2)\), by differentiation
and the sign changes in the following table. Subscripts on angle-dependent
quantities denote evaluation at the corresponding angles \(\theta_i\).

| root | isolating interval | interval for \(b(v_i)\) | necessary inequality |
| --- | --- | --- | --- |
| \(v_1\) | (0.73307, 0.73308) | (0.972417, 0.972418) | \(X_1>b(v_1)\) |
| \(v_2\) | (1.98379, 1.98380) | (1.527416, 1.527417) | \(X_2<b(v_2)\) |

All decimal endpoints here and below are rational bounds. The
[certificate](../scripts/four-strand-alexander-roots.py) checks the
table by bisection and rational interval evaluation.

For the standard block use the tridiagonal Hermitian form \(H\) with
diagonal \(r\), upper diagonal \(-q^{-1}\), lower diagonal \(-q\).
A signed generator with index \(k\) and sign \(\epsilon\) is
\(I-q^\epsilon e_k e_k^* H\), preserving \(H\).
Its folded counterpart has the same formula in dimension two after
replacing index three by one. Both word determinants are \(E^2=-t^5\).
At both roots these forms are nonsingular, so the folded trace divided
by \(E\) is real by the inverse trace formula. Likewise the standard
characteristic polynomial is
\[
 \chi(\lambda)=\lambda^3-T\lambda^2+E^2\overline T\lambda-E^2.
\]
At either root \(\chi(1)=0\), hence \(Y=(T-1)/E\) is real and
\[
 \chi(\lambda)=(\lambda-1)(\lambda^2-EY\lambda+E^2),\qquad
 \partial_\lambda\chi(1)=Ef,\qquad f=-2\sin u-Y.             \tag{1}
\]
Substitute into the [Jones trace equation](four-strand-unitary-obstruction.md#the-two-blocks)
\(s^2+s-1+(s+1)T+U=r e^{-iu}\), divide by \(E\) and take real parts.
This yields
\[
 (s+1)Y+X=s(s+2)\sin u-r\sin(2u)
 =(4-v^2)(1+2v^2-v^4)\sin u=A(v).
\]
The last step uses \(2\sin u=5v-5v^3+v^5\) and reduction modulo
\(\Delta\). Since \(s_1+1>0>s_2+1\), the two inequalities in the table
both mean **\(Y_i<2\)**.

At the first root the two Hermitian forms are positive definite,
so \(|X_1|,|Y_1|\le2\). Also \(A(v_1)>2\), giving \(Y_1>0\).
Both \(\sin u_i\) are positive. Thus \(f_1<0\).

Equality \(Y_i=2\) is impossible by algebraic conjugation. In fact
\(-\Delta=s^3-2s^2-4s+7\) is irreducible by the rational root test,
with a third root \(s_3>2\). The symmetric Laurent polynomial
\((T(t)-1)(T(t^{-1})-1)\) belongs to \(\mathbb Z[s]\) and takes
value \(Y_i^2\) at the first two roots. At the third root choose real
\(t>1\) with \(t+t^{-1}=s_3\). The identity
\[
 1-T(t)-t^5 T(t^{-1})+t^5=\det(I-B)
\]
holds as a Laurent identity since it holds on the circle. The right
side vanishes at this \(t\) by its factorization
\((1+t)(1+t^2)t\Delta\). So the symmetric polynomial takes value
\(-(T(t)-1)^2/t^5\le0\) there. It cannot equal four at any conjugate.

## A Hermitian matrix that stays regular when the Burau form degenerates

Let the word have length \(l\), with generators in matrix product order.
Write \(R\) for the \(3\times l\) matrix with columns \(d_j=e_{k_j}\).
Introduce the upper triangular matrix
\[
 W_{jj}=q^{-\epsilon_j},\qquad
 W_{jh}=d_j^* H d_h\quad (j<h).
\]
Then
\[
 W+W^*=R^* H R,\qquad \det W=e^{-iu},\qquad I-B=R W^{-1} R^* H.       \tag{2}
\]
Indeed expanding the triangular inverse by increasing index chains
selects exactly the nonempty subwords in the product of the generators,
with alternating signs starting at plus.

Every generator index occurs since the permutation is a four-cycle.
Choose one occurrence of each as the first three basis vectors in
crossing space. For each remaining occurrence take its difference from
the chosen occurrence of the same index. The resulting integral
unimodular matrix \(S\) has \(RS=[I\ 0]\). By (2) we can write
\[
 S^* W S=\begin{pmatrix} C & -D^*\\ D & iK\end{pmatrix},
 \qquad K=K^* .
\]
The top left block of the inverse has determinant \(\det(iK)/\det W\)
by complementary minors. Taking determinants in (2) and cancelling
\(\det H=rs\) gives
\[
                       \det(iK)=\Delta                        \tag{3}
\]
everywhere by continuity. In particular \(K\) stays nonsingular at
\(\pi/2\), where \(H\) degenerates.

At zero, \(K\) is purely imaginary Hermitian and nonsingular, so its
signature is zero. At \(\pi\), \(W\) has purely imaginary integral
entries in units of \(i\). Each difference basis vector gives an even
diagonal entry of \(K\), since the two diagonal contributions are
\(\pm1\) and the intervening same-index entry is \(r=0\).
Thus \(K(\pi)\) is even integral and unimodular by (3). Its signature
is divisible by eight by [van der Blij's theorem, Theorem 3.5.1 here](https://arxiv.org/pdf/1306.2002#page=17)
applied with trivial discriminant group.

There are only two simple determinant zeros. At each, the kernel has
dimension one and for a unit kernel vector \(z_i\),
\(\kappa_i=z_i^* K'(\theta_i)z_i\ne0\). The signature jumps by
\(2\operatorname{sign}\kappa_i\). These facts follow by eliminating
the nonsingular complementary block, leaving a scalar with derivative
\(\kappa_i\). Consequently the final signature must be zero and the
two \(\kappa_i\) have **opposite signs**.

## Reading the sign on the fixed line

For angles near either root but distinct from it, the Schur complement
in (2) gives
\[
 \frac{\partial_\lambda\chi(1)}{\chi(1)}
 =\operatorname{tr}(I-B)^{-1}
 =\operatorname{tr}\bigl(H^{-1}(C-i D^* K^{-1}D)\bigr).
\]
Multiply by \(\theta-\theta_i\) and take the limit. The simple pole
of \(K^{-1}\) has coefficient \(z_i z_i^*/\kappa_i\), by the same
scalar elimination. Therefore
\[
 \frac{f_i}{r_i s_i\Delta'(\theta_i)}
 =-\frac{n_i}{\kappa_i},\qquad
 n_i=(D_i^*z_i)^* H_i^{-1}(D_i^*z_i).                         \tag{4}
\]
Here primes are derivatives in \(\theta\). The vector \(D_i^*z_i\)
cannot vanish since \(S^* W_i S\) is invertible. Moreover
\(H_i^{-1}D_i^*z_i\) is fixed by \(B_i\). Indeed the block matrix
maps \((0,z_i)\) to \((-D_i^*z_i,0)\), so its inverse has top left
block killing \(D_i^*z_i\). Apply (2).

The denominator on the left of (4) is negative at **both** roots.
At the first, \(\Delta\) decreases and \(s_1>0\). At the second,
\(\Delta\) increases and \(s_2<0\). Since \(n_1>0\) and \(f_1<0\),
we obtain \(\kappa_1<0\), hence \(\kappa_2>0\).

Suppose \(Y_2>2\). Then \(f_2<0\), so (4) gives \(n_2<0\). This
is the \(H_2\)-norm squared of the fixed vector just constructed.
But \(H_2\) has two positive directions and one negative direction
(its eigenvalues are \(r_2,r_2\pm\sqrt2\)). The orthogonal complement
of this negative fixed line is invariant and positive definite, so
both other eigenvalues must have modulus one. This contradicts the
quadratic in (1) for \(Y_2>2\). With equality already excluded, this
proves the second inequality.

## An invariant cone for short runs

Work at the second root and put \(\alpha=(\pi-\theta_2)/2\),
so \(v_2=2\cos\alpha\). For folded generator matrices \(C_a,C_b\)
put \(L=iq\) and use the determinant-one matrices
\(-C_a/L,-LC_b^{-1}\). Their traces are both \(v_2\), and their
product has trace \(v_2^2-1\). These same three traces occur for
\[
 F=\begin{pmatrix}\cos\alpha&\rho\\-\sigma&\cos\alpha\end{pmatrix},
 \qquad G=F^t,\qquad
 \rho=\frac{1+\sqrt{v_2^2-3}}2,\quad \sigma=1-\rho .
\]
Indeed \(\rho\sigma=\sin^2\alpha\). This suffices for equality of all
positive word traces. Cayley–Hamilton shortens repeated letters,
including cyclic repetitions, leaving alternating products whose
traces are determined by the product trace.

Since \(Z\) acts by \(t^3 I\), restoring the scalars and dividing by
\(E\) gives
\[
 X_2=(-1)^{m+1}\operatorname{tr}
      (F^{p_1}G^{q_1}\cdots F^{p_j}G^{q_j}).
\]
Here \(P+Q\) is odd and \(t^{3m} L^{P-Q}/E=i^{4-6m}=(-1)^m\).
Let \(J\) interchange the two coordinates. Since \(G=JFJ\), the
matrix inside the trace is the product over consecutive run lengths
\(n=p_1,q_1,\ldots,p_j,q_j\) of
\[
 M_n=F^nJ=S_n\begin{pmatrix}\rho & h_n\\h_n&-\sigma\end{pmatrix},
 \qquad S_n=\frac{\sin(n\alpha)}{\sin\alpha},\quad
 h_n=\frac{\cos(n\alpha)}{S_n}.
\]
For \(1\le n\le20\) the certificate gives \(S_n>0\) and
\(-0.19<h_n<1\). It uses the recurrence \(a_{n+1}=v_2a_n-a_{n-1}\)
for \(S_n\) and \(2\cos(n\alpha)\). Also \(\rho>0.983\).

Consider the cone of vectors with positive first coordinate and
slope \(y\in[-0.4,2]\). Each matrix takes this cone strictly inside
itself. The first coordinate multiplier \(S_n(\rho+h_n y)\) is
positive, and the new slope
\[
                \frac{h_n-\sigma y}{\rho+h_n y}
\]
decreases in \(y\) and increases in \(h_n\), since the respective
derivative numerators are \(-\rho\sigma-h_n^2\) and
\(\rho+\sigma y^2\). Its extremes are bounded by
\[
 -0.4<\frac{-0.19-2(0.017)}{0.983-0.38},\qquad
 \frac{1+0.4(0.017)}{0.983-0.4}<2.
\]
Thus in the basis of the two boundary rays the product has strictly
positive entries. Its determinant is one since the number of runs
is even. Its diagonal product exceeds one, hence its trace exceeds
two. For \(m=3\) this contradicts the upper bound on \(X_2\).

The same argument covers longer runs whenever every \(S_n\ne0\)
and every \(h_n\) lies in the displayed interval. Factor out the
sign of each \(S_n\). If the number of negative signs is \(k\),
the obstruction applies whenever \(m+1+k\) is even. This includes
families with \(m=2\). For example, the certificate checks that
lengths 26 through 44 satisfy the same slope bounds with **negative**
\(S_n\). If every length belongs to \([1,20]\cup[26,44]\), then
the number in the second interval must be even for \(m=2\) and odd
for \(m=3\). In particular all folds
\(Z^2 a^{19} b^{-26}(a b^{-1})^k\), \(k\ge2\), fail the test.

The interval condition cannot simply be
extended to all lengths through 21 by a better common cone. In fact
\(|\operatorname{tr}(M_1 M_{21})|<2\), as checked in the certificate.

[FourStrandFoldedCone](../Proofs/FourStrandFoldedCone.lean) checks
the ordered matrix argument in Lean. In the theorem
`Jones.TL₄.FoldedCone.two_lt_trace`
each factor has the sign of \(S_n\) removed, with local variables
\(s=|S_n|,\ r=\rho s,\ c=h_n s\). Its determinant is \(-1\).
The proof uses the basis \((5,-2),(1,2)\) and clears the positive
denominator 12. It applies to arbitrary nonempty lists of pairs.

## Reproducing the arithmetic

Run the following from the repository root.

~~~sh
python3 scripts/four-strand-alexander-roots.py
python3 scripts/four-strand-alexander-roots.py 3 1 4 1 5 1 7
~~~

The second command tests \(Z^3ab^{-4}ab^{-5}ab^{-7}\). Its normalized
trace modulo \(\Delta\) is \(-126v+265v^3-52v^5\). It passes the
first inequality but fails the second. Passing a test is only a
necessary condition for a lift.

The optional evaluator works over \(\mathbb Z[v]/(\Delta)\) at both
roots. It uses formal letters \(F,G\) with the three specified traces
and basis expressions \(I,F,G,FG\). Right multiplication reduces by
\(F^2=vF-I,\ G^2=vG-I\) and
\[
 GF=v(F+G)-I-FG,\qquad FGF=(v^2-1)F-vI+G .
\]
These identities follow by adding each determinant-one matrix to its
inverse, applied also to \(FG\). They work even at the first root
where the real model above is unnecessary. To decide a sign, reduce
to degree at most five, check for zero, then bisect until the interval
excludes zero. This terminates because \(v^2=2-s\) has degree three
and norm \(-1\), so cannot be a square in that cubic field. Thus
\(v\) has degree six.

The signature argument is a paper proof. The script checks
the scalar bounds and implements the trace test. Neither proves
existence of a unit-Jones lift or excludes every fold.
