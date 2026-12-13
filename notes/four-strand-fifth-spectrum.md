# Writhe five forces a scalar fold at a fifth root

**Theorem (paper proof).** Suppose a four-braid of writhe five closes
to a knot with normalized Jones polynomial one. At every primitive
fifth root \(y\) with \(t=-y\), its folded Burau matrix is **\(-I\)**.
In particular the integral folded matrix at \(t=-1\) is \(-I\bmod 5\),
so its trace is \(-2\bmod 25\). This has **no restriction on runs**.
Mirror first for writhe minus five.

The proof uses the integral length of a line in the three-dimensional
representation to distinguish conjugacy classes in the two-dimensional
representation. The relevant square classes are in the residue field
at **the same root** where a Hermitian form changes signature under
Galois conjugation.

## Restricting the spectrum

Write \(y=\exp(2\pi i/5)\), \(O=\mathbb Z[y]\), \(r=y+y^{-1}\),
\(\pi=1-y\). We have \(r^2=1-r\) and \(O/(\pi)=\mathbb F_5\).
The real elements of \(O\) form \(\mathbb Z[r]\) by comparison in
the power basis. Write \(N_+\) for its norm, so
\(N_+(a+br)=a^2-ab-b^2\). All conjugates of \(\pi\) are associates,
since \(1-y^j\) for \(1\le j<5\) divides \(1-y\) and conversely.
Their product is 5.

Use the [standard and folded matrices](four-strand-trace-formula.md)
\(B,M\) with traces \(T,U\) and determinants \(y^5=1\). They preserve
the Hermitian matrix \(h=G/\pi\) and its leading two-row restriction,
where
\[
  G=\begin{pmatrix}1-y&-1&0\\ y&1-y&-1\\0&y&1-y\end{pmatrix}.
\]
Indeed each generator is \(I-e_j e_j^* G\) in the appropriate dimension,
acting by \(y\) on the \(j\)-th line and fixing its orthogonal complement.
The leading minors of \(h\) are \(1,(1-r)/(2-r),-r/(2-r)\).
Thus \(M\) is unitary in a positive definite form at both embeddings.
For \(B\) the signature is \((2,1)\) here and positive definite at
\(y\mapsto y^2\), which sends \(r\) to \(-1-r\).

The trace \(U\) is real since the two eigenvalues are reciprocal
and have modulus one. Both conjugate values lie in \([-2,2]\).
For \(U=a+br\) this gives \(\sqrt5 |b|\le4\), leaving the nine rows below.
The [Jones trace identity](four-strand-unitary-obstruction.md#the-two-blocks)
at \(s=-r\) determines the other trace and characteristic polynomial:
\[
 T=(2+r)(2r+y^3-y^2-U),\qquad
 \chi(X)=X^3-TX^2+\overline T X-1.
\]
Let \(D=(T\overline T)^2-4(T^3+\overline T^3)+18T\overline T-27\)
be the discriminant of \(\chi\).

| \(U\) | \(D\) | \(N_+(D)\) |
|---|---|---:|
| \(-2\) | \(3684+2288r\) | −92080 |
| \(-1-r\) | \(2741+1672r\) | 134545 |
| \(-1\) | \(1734+1077r\) | −20691 |
| \(-r\) | \(1361+787r\) | 161845 |
| \(0\) | \(868+528r\) | 16336 |
| \(r\) | \(481+307r\) | −10555 |
| \(1\) | \(294+149r\) | 20429 |
| \(1+r\) | \(37+24r\) | −95 |
| \(2\) | \(36-48r\) | 720 |

All are positive here. At the definite embedding the discriminant
must be nonpositive, since the product of the three root differences
divided by the product of the roots is purely imaginary when all roots
have modulus one. Thus only **\(-2,-1,r,1+r\)** survive. At the original
embedding each has two roots off the circle, paired by
\(z\mapsto1/\bar z\). Their eigenvectors are isotropic and span a
nondegenerate indefinite plane, since they are orthogonal to the
remaining eigenline and \(h\) is nonsingular. The remaining line
is positive.

## The fold modulo the ramified prime

Reduction of the determinant-one folded image to
\(\mathrm{SL}_2(\mathbb F_5)\) is an isomorphism. Here are details
so the proof does not depend on enumerating a group.
The generators \(a,b\) reduce to the elementary shears, and
\((ab)^3=Z\) acts by \(-y^3 I\). Multiplying both generators by
\(Z^4\) makes their determinants one without changing the reductions.
This proves surjectivity by row reduction.

If a determinant-one image \(P\) is identity modulo \(\pi^2\), then
\(2-\operatorname{tr}P=\det(I-P)\) is divisible by \(\pi^4\).
The trace list above shows that only 2 works. Indeed the only other
possibilities congruent to 2 are \(r,-1-r\), and their differences
from 2 have real norm five. Hence \(P=I\) by positive unitarity.
Now elements in the kernel modulo \(\pi\) commute since their
commutators are identity modulo \(\pi^2\). A nonscalar element
in the kernel would have two distinct eigenlines, the common
eigenlines of this abelian normal subgroup. The original folded
generators normalize the subgroup and have order five, so each
would leave both lines fixed, contradicting noncommutation.
The only scalar in the kernel is \(I\).

For trace \(r\) the reduction has trace 2 and is nonidentity.
Conjugate by an embedded three-braid to put it in upper triangular
form. The matrices \(Z^4 a\) and \((Z^4 a)^2\) reduce to the upper
shears by 1 and 2, and have traces \(-1-r\) and \(r\), respectively.
Their inverses have the same traces. This accounts for all four
nonidentity upper shears by injectivity. Thus for \(U=r\) the
upper entry must be \(2\) or \(-2\). The integral folded matrix
at \(y=1\) reduces to the very same matrix modulo five. By the
[quadratic slope identity](four-strand-folded-signature.md#a-quadratic-form-at-minus-one)
its upper entry must be a square modulo five since its trace is
2 modulo five and \(w=5\). This eliminates **\(r\)**.

For \(U=1+r\) apply the same reasoning to \(-M\) (the scalar
\(-I=Z^5\) is in the image). Its reduction is a shear by \(\pm1\)
after conjugation. Since \(-1\) is a square, we may arrange
\[
                     M\bmod\pi=\begin{pmatrix}-1&1\\0&-1\end{pmatrix}.
                     \tag{1}
\]

## Integral lengths of eigenvectors

For the next two rows the positive eigenline has an eigenvalue
in \(O\). Substitution into \(\chi\) gives the following data,
where \(N\) is the degree-four norm from \(\mathbb Q(y)\).

| \(U\) | root \(\lambda\) | \(\chi'(\lambda)\) | \(N(\chi'(\lambda))\) |
|---|---|---|---:|
| \(-1\) | \(y\) | \(-4-4y+y^3\) | 121 |
| \(1+r\) | \(-1\) | \(-1-2y-2y^2\) | 5 |

Choose a primitive \(O\)-eigenvector \(v\), meaning its coordinates
generate the unit ideal. For completeness, \(O\) is norm Euclidean.
Write a field element as \(\sum_{j=0}^4 x_j y^j\) with rational
coefficients. The same element is obtained after adding \(1/2\)
to all five coefficients. Round to the nearest integers for each
of these two choices. The two squared rounding errors at one
coordinate sum to at most \(1/4\). One choice therefore has
\(\sum e_j^2\le5/8\). For \(E(z)=\sum e_j z^j\), orthogonality of
fifth roots gives
\[
 |E(y)|^2+|E(y^2)|^2=(5\sum e_j^2-E(1)^2)/2\le25/16<2.
\]
Their product is less than one, as required for Euclidean division.
Clear denominators in a field eigenvector and divide out the gcd.

Set \(\nu=v^*Gv/\pi\). This belongs to \(\mathbb Z[r]\) since
\(G\bmod\pi\) is alternating and conjugation acts trivially on the
residue field. Both real values of \(\nu\) are positive by the
signature argument. The spectral projector identity is
\[
 \operatorname{adj}(\lambda I-B)=\chi'(\lambda)\frac{vv^*G}{\pi\nu}.       \tag{2}
\]
Indeed both sides act by \(\chi'(\lambda)\) on the eigenline and
vanish on its orthogonal complement. Multiply on the right by
\(\operatorname{adj}G\). Since \(\det G=\pi(1+y^2)\) with \(1+y^2\)
a unit, primitivity on both sides of \(vv^*\) gives
\(\chi'(\lambda)/\nu\in O\). Thus the positive integer \(N_+(\nu)\)
has square dividing 121 or 5. It is 1 or 11.
Both real conjugates of \(\nu\) coincide modulo \(\pi\), so
\[
                  \nu^2\equiv N_+(\nu)\equiv1\pmod\pi.
\]
In particular \(\nu\) reduces to a **nonzero square** in \(\mathbb F_5\).

On reduction, \(k=(1,0,1)^t\) spans the radical of \(G\) and
is fixed by the three generators. On the quotient, in coordinates
\(q(u)=(u_1-u_3,u_2)^t\), the action is the folded matrix and
the induced form has rows \((0,-1),(1,0)\). This follows by
substitution of the three changed rows.

* For **\(U=-1\)** the reduction of \(\lambda=y\) is 1, which is
  absent from the quotient spectrum. Thus \(v=c k\bmod\pi\) with
  \(c\ne0\). Taking an integer lift of \(c\), the radical property
  kills both cross terms modulo \(\pi\) in the length of
  \(ck+\pi u\), and \(k^*Gk=2\pi\). Hence \(\nu=2c^2\bmod\pi\),
  a nonsquare.
* For **\(U=1+r\)** use (1). The eigenvector at \(-1\) must
  satisfy \(q(v)=(c,0)^t\bmod\pi\) with \(c\ne0\) since the radical
  is fixed. Here \(T=-1\bmod\pi\). The left side of (2) is
  \(B^2-(1+T)B+(1+T+\bar T)I\), inducing \(M^2-I\) on the quotient,
  with upper right entry \(-2\). But
  \(\chi'(-1)=-5+6\pi-2\pi^2\), so \(\chi'(-1)/\pi=1\bmod\pi\).
  The right side of (2) has upper right entry \(-c^2/\nu\) on the
  quotient. Again \(\nu=c^2/2\bmod\pi\) is a nonsquare.

This proves both exclusions. The sole remaining trace \(-2\) forces
\(M=-I\) by unitarity, also at all conjugate roots. For the integral
fold \(A\) at \(y=1\), every entry of \(I+A\) is divisible by 5,
so \(2+\operatorname{tr}A=\det(I+A)\) is divisible by 25.

Run `python3 scripts/four-strand-fifth-spectrum.py` for an independent
check of the tables and the folded reduction by exact arithmetic.
The [geometric reduction](four-strand-fifth-axis.md) uses the
standard three-dimensional matrix to rule out the scalar case.
