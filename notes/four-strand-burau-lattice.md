# Four-braids with a monomial Burau trace

Let \(b\) be a four-braid with four-cycle permutation and writhe \(w\).
Write \(B\) for its reduced Burau matrix in the
[column convention](four-strand-trace-formula.md) and \(T=\operatorname{tr}B\).
Set \(R=\mathbb Z[t^{\pm1}]\), with involution \(t^*=t^{-1}\),
and use conjugate transpose on matrices. Put
\[
 G=\begin{pmatrix}1+t&-1&0\\-t&1+t&-1\\0&-t&1+t\end{pmatrix},
 \qquad h=G/(1+t),\qquad \mathcal U=\{C\in GL_3(R): C^*GC=G\}.
\]
The form \(h\) is Hermitian. Every Burau generator preserves it.

**Theorem (paper proof).** The following conditions are equivalent.

1. At every \(|t|=1\), all eigenvalues of \(B(t)\) have modulus one.
2. The single Laurent identity \(\operatorname{tr}(B(t)^{13})=T(t^{13})\) holds.
3. \(T=-t^u\) for some integer \(u\).

When they hold, exactly one of the following occurs.

* \(w=3u\), \(u\) odd, and \(B^4=t^{4u}I\).
* \(u=2k\) with \(k\) odd. Put \(l=w-4k\), also odd.
  Then \(B\) is **conjugate in \(\mathcal U\)** to the matrix of
  \[
        H^k\sigma_1^l,\qquad H=\sigma_2\sigma_1\sigma_3\sigma_2 .
  \]

In the second case the two braids also have conjugate folds in \(B_3\).
Thus their entire families of powers with added full twists agree in
both trace blocks. The first case has the traces of the corresponding
rotation. The distinction between integral isometry and braid conjugacy
is essential for unknot detection.

## Jones consequence

Mirror to positive writhe. Among four-braid knots satisfying any of
the three conditions, **unit Jones is equivalent to membership in one
of these three rows**.

| \(w\) | \(T\) | Standard matrix condition | Fold up to conjugacy |
|---|---|---|---|
| 3 | \(-t\) | \(B^4=t^4 I\) | \(\sigma_1\sigma_2\sigma_1\) |
| 3 | \(-t^2\) | \(\mathcal U\)-conjugate to the matrix of \(H\sigma_1^{-1}\) | \(Z\sigma_1^{-3}\) |
| 1 | \(-t^2\) | \(\mathcal U\)-conjugate to the matrix of \(H\sigma_1^{-3}\) | \(Z\sigma_1^{-5}\) |

Here \(Z=(\sigma_1\sigma_2)^3\) in \(B_3\). In fact each of the
last two rows is also equivalent to **unit Jones and that particular
fold**, at the given writhe, without a prior spectral hypothesis.
Consequently this gives an integral normal form for both negative
parabolic cases in the [folded table](four-strand-unitary-obstruction.md#the-other-folded-images).
The positive parabolic and hyperbolic cases of unit Jones must have
spectral radius greater than one somewhere on the circle.

## A Frobenius test

For any integral Laurent matrix,
\(\operatorname{tr} B^{13}\equiv T(t^{13})\pmod{13}\).
Rotate the closed paths of length 13 in the trace expansion.
Only the constant paths have orbits of size one. Their contribution
modulo 13 is the thirteenth power of the trace, giving the congruence.
Under (1), every coefficient on either side has absolute value at
most three, by integration on the circle. Hence equality holds.

Conversely suppose (2). The second elementary symmetric function is
the determinant times the reciprocal trace, since \(B^{-1}\) is
similar to \(B^*\) over the fraction field. The same holds for
\(B^{13}\). The determinants match too, so \(B(t)^{13}\) and
\(B(t^{13})\) have identical characteristic polynomials.

At \(t=1\) the matrix acts on the lattice of coordinate sum zero in
\(\mathbb Z^4\) by a four-cycle. The basis is the three consecutive
differences. The eigenvalues \(-1,i,-i\) are distinct and individually
fixed by thirteenth powering. Thus for each analytic branch
\(\lambda(e^x)\) near \(x=0\),
\(\lambda(e^{13x})=\lambda(e^x)^{13}\). The local logarithm of
\(\lambda(e^x)/\lambda(1)\) satisfies \(f(13x)=13 f(x)\), so only
its linear coefficient can be nonzero. All three slopes are real,
since \(h\) is positive definite on a circle arc about one.
Hence the two branches starting at \(i,-i\), conjugate for real
\(x\), have equal slopes and cancel. The trace is \(-e^{ux}\).
As a Laurent polynomial it must have integer exponent \(u\), for
example by comparing leading terms as \(x\to+\infty\) after analytic
continuation. This proves (3).

Since \(w\) is odd, reciprocity now gives
\[
                \chi_B(X)=(X+t^u)(X^2+t^{w-u}).                 \tag{1}
\]
This proves (1) of the theorem, including at the degenerate parameters.

## The only possible denominator

If \(w=3u\), (1) gives the scalar fourth power immediately. Assume
otherwise and put \(p=3u-w\). The orthogonal projector onto the
\(-t^u\) line over \(\mathbb Q(t)\) is
\[
         P=\frac{t^{u-w}B^2+I}{1+t^p}.
\]
Indeed it acts as identity on that line and as zero on the quadratic
summand. Orthogonality follows on a positive definite arc, hence as
a rational identity. The leading minors of \(h\) show it is positive
definite for \(|\arg t|<\pi/2\).

Each root of \(1+t^p\) has even order \(2d\). For any such order
with \(d>2\), the conjugate root \(e^{i\pi/d}\) is in this positive
arc. At that root all three eigenvalues have the same square by (1).
Unitarity implies diagonalizability there, so the **whole numerator
matrix** vanishes. The cyclotomic factor therefore cancels over \(R\).
All factors are simple, using \(|p|\) for negative \(p\).

At \(t=i\) every generator fixes \((1,1+i,i)^t\).
Thus \((1+i^u)(1+i^{w-u})=0\). If \(u\) is odd this forces
\(w-u\equiv2\bmod4\) and \(4\mid p\). Neither order two nor order
four can then occur in the denominator. This would give an integral
\(P(1)\). But the orthogonal projection onto the alternating line of
a four-cycle sends a difference of two cyclically adjacent coordinate
vectors to half an alternating vector, which is nonintegral.

We conclude \(u\equiv2\bmod4\) and \(p\) is odd. Order four is
absent again. We have proved
\[
          Q=(1+t)P\in M_3(R),\qquad P\notin M_3(R).               \tag{2}
\]

## The line and its integral complement

Factor \(Q=v f\) with \(v\) a column and \(f\) a row, both over \(R\),
choosing the entries of \(v\) to have gcd one. This is possible
because \(R\) is a unique factorization domain and \(Q\) has rank
one. A fraction multiplying a primitive column into \(R^3\) has to
belong to \(R\). Since \(fv=1+t\), the entries of \(f\) also have
gcd one by (2).

By orthogonality \(v^*G=c f\) for \(c\in R\), using the same gcd
argument. Then \(v^*h v=c=c^*\), and multiplication by the adjugate
of \(G\) gives \(c\mid\det G=(1+t)(1+t^2)\).
The symmetric divisors are \(\pm1,\pm(t+t^{-1})\), since a symmetric
Laurent polynomial has even span. At one, \(v(1)\) is a nonzero
integral multiple of a primitive alternating vector, of ordinary
squared length four, and \(h(1)\) is half the ordinary form in the
difference basis. Consequently
\[
             c=s=t+t^{-1},\qquad v^*G=s f.                       \tag{3}
\]

Put \(N=\ker f\subset R^3\), \(a=(w-u-1)/2\) and \(J=t^{-a}B|_N\).
Then \(J^2=-tI\) and \(J\) preserves the form. Here is an explicit
way to see that \(N\) has an \(R\)-basis \(e,Je\). Adjoin \(z\)
with \(z^2=-t\), obtaining \(S=\mathbb Z[z^{\pm1}]\) with \(z^*=z^{-1}\).
Let \(z\) act on \(N\) by \(J\). The map
\[
    n\longmapsto n+z^{-1}Jn
\]
identifies that \(S\)-module with the \(t^a z\) eigenspace of \(B\)
in \(S^3\). To recover the inverse, split a column into its two
coefficients for the \(R\)-basis \(1,z^{-1}\) and compare the
eigenvalue equation. The eigenspace is a line over the fraction
field, so the same primitive column argument in the unique
factorization domain \(S\) gives a free module of rank one.

The row of signed two-row minors of \([e,Je]\) is a unit multiple
of \(f\). Indeed over the fraction field it is proportional to \(f\).
No prime element of \(R\) divides all the minors. Otherwise localize
at that prime, where a coordinate of \(f\) is a unit and a column
with \(f\)-value one completes \(e,Je\) to a basis. Consequently
\(\det[e,Je,v]\) is \(1+t\) times a unit.

The restriction of \(h\) to \(N\) is integral. Over \(\mathbb Q\)
at \(-1\), \(f(-1)\ne0\) since \(f\) has gcd one. Thus by (3) the
plane cut out by \(f(-1)\) is the alternating orthogonal complement
of a nonradical vector in dimension three. It contains the radical
and is totally isotropic. This cancels \(1+t\) in every pairing.
Taking determinants in the orthogonal basis decomposition gives
\[
     \det(h|_N)\,s=(1+t)(1+t^{-1})\det h=s.
\]
Write the matrix on \(e,Je\) as
\(\left(\begin{smallmatrix}d&b_0\\b_0^*&d\end{smallmatrix}\right)\).
Invariance gives \(b_0^*=-t^{-1}b_0\), so over \(S\)
\[
       (d+z^{-1}b_0)(d-z^{-1}b_0)=1.
\]
Both factors are units, hence signed monomials. They are exchanged
by \(z\mapsto-z\), so both have degree zero. Positivity at one
gives \(d=1,\ b_0=0\).

## Gluing back the ambient lattice

Over \(\mathbb Q\) at \(-1\) the columns \(e,Je\) span the plane
of \(f(-1)\), by the minor identity. The vector \(v(-1)\) lies
in that plane. In it the operator \(t^{-a}B\) swaps \(e,Je\)
and acts on \(v(-1)\) by \(\tau=(-1)^{a+1}\). Thus
\[
          (e+\tau Je)(-1)=m v(-1)
\]
for some nonzero rational \(m\). Put \(n=e+\tau Je\) and
\(x=(n-mv)/(1+t)\in\mathbb Q[t^{\pm1}]^3\). Orthogonality
and the computed norms give
\[
                   h(x,x)=\frac{2+m^2 s}{(1+t)(1+t^{-1})}.
\]
Since \(h\) has at most a simple pole, the numerator vanishes at
\(-1\). Hence \(m=\pm1\). Change the sign of \(v\) to make \(m=1\).
The numerator of \(x\) is now integral and divisible by the monic
\(1+t\) over \(R\). Hence \(e,Je,x\) are an **integral basis**, by
the determinant above.
All their pairings and the matrix of \(B\) in this basis are
determined by \(w,u\), since \(v=e+\tau Je-(1+t)x\),
\(Bv=-t^u v,\ Be=t^a Je,\ BJe=-t^{a+1}e\).

For the claimed model braid, write \(e_1,e_2,e_3\) for the column
basis and \(v_0=(1,1+t,t)^t\). Direct multiplication gives
\[
 H:e_1\mapsto t^2 e_3,\quad e_3\mapsto e_1,\quad
 v_0\mapsto-t^2 v_0 .
\]
Also \(\sigma_1\) fixes \(v_0,e_3\) and scales \(e_1\) by \(-t\).
For \(k,l\) as in the theorem this gives trace \(-t^u\) and writhe
\(w\). The permutation is a four-cycle since the two pairs are
exchanged and the square flips each pair. The two integral bases
just constructed therefore give the isometry conjugating the matrices.

## Passing back to braids

At \(-1\), \(G\) induces a unimodular alternating form on the
quotient by its radical, with coordinates \((x_1-x_3,x_2)\).
The induced action is the integral folded action, so an isometry
gives conjugacy in \(SL_2(\mathbb Z)\). Projective conjugacy there
gives conjugacy of the folds modulo the center of \(B_3\), and equal
writhe removes the central ambiguity. If \(w=3u\), (1) instead gives
folded trace zero at \(-1\) after subtracting the radical eigenvalue
one. The [half-twist argument](four-strand-half-twist-fold.md) then
identifies the fold with that of \((\sigma_1\sigma_2\sigma_3)^u\).
That rotation power has standard trace \(-t^u\) by its eigenvalues
\(-t,it,-it\) before powering.

We can now apply the [Jones formula](four-strand-trace-formula.md)
to the corresponding model, and the
[periodic and reducible calculation](four-strand-unitary-obstruction.md#detection-for-periodic-and-reducible-four-braids)
gives the three rows. Conversely at the two listed parabolic folds,
unit Jones forces \(T=-t^2\) by the
[characteristic polynomial table](four-strand-unitary-obstruction.md#application-to-full-twists-of-proper-powers).
This proves the stated Jones consequence.

The unresolved step is to recognize which of these integral changes
of basis are geometric. It would be unsafe to identify all integral
isometries with Burau matrices. See
[Lee on Salter's question](https://arxiv.org/abs/2412.11853) for
obstructions to surjectivity even in a more restricted target group.

## Only two lines to recognize

The [pair-preserving factor theorem](four-strand-pair-half-twist.md)
applies this criterion to an infinite family with an arbitrary
four-braid conjugator.

In the nonrotation case, call a line *geometric* if it is spanned
by \(C e_1\) for the Burau matrix \(C\) of some braid. These lines
correspond to moving the first standard arc by braids. The following
four conditions are equivalent.

1. The plane \(N\) contains a geometric line.
2. One of the lines \(R e,R Je\) from the integral basis is geometric.
3. Both are geometric.
4. Some braid conjugate with matrix \(D\) satisfies the one Laurent test
   \[
                          (1+t)D_{11}-D_{21}=0.                  \tag{4}
   \]

In fact any integral vector of \(h\)-norm one in \(N\) is a signed
monomial multiple of \(e\) or \(Je\). If its coordinates are
\(r_1,r_2\), the constant coefficient of \(r_1^*r_1+r_2^*r_2=1\)
is the sum of squares of all their integral coefficients. This also
shows that the unordered pair of lines is intrinsic. The matrix \(B\)
interchanges them, proving the equivalence of 1–3. Each is orthogonal
to its image, giving (4) after moving a geometric vector to \(e_1\).

Conversely let \(y=C e_1\) and \(D=C^{-1}BC\) as in (4). Then
\(h(y,By)=0\) and \(h(y,B^{-1}y)=0\). By (1),
\[
           B+t^{w-u} B^{-1}=-(t^u+t^{w-2u})P .
\]
Thus \(h(y,Py)=h(Py,Py)=0\). This forces \(Py=0\) by (3), so \(y\in N\).

**Conditional detection.** In either negative parabolic row of the
Jones table, (4) suffices to prove that the knot is trivial assuming
the four-strand faithfulness result claimed in
[Bharathram, Birman and Brendle, v2](https://arxiv.org/abs/2607.05283v2).
Indeed \(D^2 e_1=-t^{w-2} e_1\). Since \(D^2\) preserves the
orthogonal complement too, it commutes with the first Burau generator.
Under faithfulness the square of the conjugate braid commutes with
\(\sigma_1\). A pseudo-Anosov square cannot commute with this
nonperiodic reducible element, by
[González-Meneses and Wiest, proof of Proposition 4.2](https://www.numdam.org/article/ASENS_2004_4_37_5_729_0.pdf#page=7).
This excludes a pseudo-Anosov braid since its square would be
pseudo-Anosov as well. Periodicity is impossible by the parabolic
fold. The reducible case gives the stated model braid and trivial
closure. Conversely each model passes (4) in the displayed coordinates.
This characterizes **reducibility** under faithfulness. It leaves open
whether there are pseudo-Anosov realizations and what their closures are.

### Independent Lean proof of commutation

[FourStrandBurauDeterminant](../Proofs/FourStrandBurauDeterminant.lean)
supplies the reciprocal Cayley–Hamilton identity and the two parabolic
trace calculations.
[FourStrandParabolicFold](../Proofs/FourStrandParabolicFold.lean)
proves **unitJones_commute** from the challenge knot and unit coefficient
hypotheses, the folded trace row and (4) on positive rational parameters.
The conclusion holds on every column at every nonzero rational parameter.
The theorem takes a word in the chosen coordinates, so it can be applied
to the conjugate directly.

The proof avoids the integral classification. Write \(d=t^{w-2}\)
and use the pairing \(u^t G(t)v\) between the reciprocal and forward
parameters. For \(x=B e_1,\ y=(B^2+dI)e_1\) and their reciprocal
counterparts \(x',y'\), Cayley–Hamilton and invariance give
\[
             \begin{pmatrix}x'^t\\y'^t\end{pmatrix}
             G(t)[x,y]=\begin{pmatrix}1+t&0\\0&0\end{pmatrix}.
\]
All vectors are in their respective first-root orthogonal planes.
At \(t\ne0,-1\) rational the plane pairing is nondegenerate. Hence
one pair of columns is dependent, so \(y=0\) or \(y'=0\). The theorem
**reciprocal_zeros** interpolates using one zero in each reciprocal
pair, which gives the square identity even at \(-1\). Commutation
then follows from the rank-one formula for the first generator.
No braid faithfulness hypothesis is used in Lean. The circle argument,
integral classification and passage from matrices to knots above are
paper arguments.
