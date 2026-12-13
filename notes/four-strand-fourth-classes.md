# Two conjugacy classes per writhe modulo fourth powers

Let \(a,b,c\) be the generators, \(A,B,C\) inverse letters in
words, and \(F=(abc)^4\). Mirror to \(w=1,3,-5\) using the
[writhe bound](four-strand-unitary-obstruction.md).
Use \(y=-t\), and specialize at \(y=i\) throughout.
Let \(U\) denote the folded trace.

**Theorem (paper proof with a Gaussian matrix certificate).**
A four-braid of the indicated writhe closing to a knot with unit
Jones must be conjugate in
\(\Gamma_4=B_4/\langle\!\langle a^4\rangle\!\rangle\)
to exactly one of the following two representatives in its row.

| Writhe | \(U=0\) | \(U\ne0\) | Nonzero value of \(U\) |
|---|---|---|---|
| 1 | \(c a B\) | \(b c A B a\) | \(1+i\) |
| 3 | \(c a b\) | \(c a b A b\) | \(-1+i\) |
| \(-5\) | \(F^{-2} c a b\) | \(F^{-4} c a b A b\) | \(-1+i\) |

In fact the table characterizes the knot permutation, Jones
value and Alexander value required at this root, given the writhe.
It does not assert equality of the polynomials. Representative
writhes only need to agree modulo four in this quotient.

An independent [single end run argument](#a-single-end-run-modulo-fourth-powers)
below rules out writhe five of either sign whenever the word
reduces to a single end run modulo fourth powers. It also removes
the negative residue exception for writhe three in the
[power quotient test](four-strand-power-quotient.md).

## The two tests

Use \(B(y)\) for the standard matrix. Write \(v=(1,1-i,-i)^t\)
and use the [fourth-power group calculation](four-strand-fourth-group.md).
In the basis \(e_1,e_2,v\), put
\[
             B(i)=\begin{pmatrix} A&0\\ z&1\end{pmatrix},
             \qquad M=\text{folded matrix at }i .
\]
In formulas \(A\) denotes a matrix. Both two-dimensional
determinants are \(i^w\). Since \(s=t+t^{-1}=0\), the
[Jones identity](four-strand-unitary-obstruction.md#the-two-blocks)
becomes
\[
                  \operatorname{tr} A+U=(1-i)(-i)^{-(w+1)/2}.           \tag{1}
\]
Put \(D(y)=\det(I-B(y))\), and write a dot for \(y\,d/dy\) at \(i\).
The [determinant identity](four-strand-unitary-obstruction.md#consequences-and-verification-boundary)
gives \(D=(1-y)(1+y^2)(-y)^{(w-3)/2}\Delta(-y)\), where the
required Alexander polynomial is one for \(w=1,3\) and
\(1-(2-s)^2(2+s)\) for \(w=-5\). Thus
\[
   \mathcal D=\frac{\dot D}{-2(1-i)}
               =\begin{cases}i&w=1,\\1&w=3,\\-7&w=-5.\end{cases}        \tag{2}
\]
Both tests descend to \(\Gamma_4\). For (2) only the last column
can contribute to the derivative in the fixed basis, since that
column of \(I-B(i)\) is zero. Its derivative is determined by
\(\dot Bv\). In particular multiplying by \(F^{2j}\) changes
\(\mathcal D\) by
\[
                         4j\,\det(I-A)/(1-i).                          \tag{3}
\]
The fold at the root and \(B(i)\) are unchanged.

## Finite linear parts

The folded group has order 96, and the kernel of folding in
\(\Gamma_4\) has linear part \(Q_8\). The permutation in this
kernel factors through \(Q_8/\{\pm I\}\). The
[certificate](../scripts/four-strand-fourth-classes.py) first
uses just these two small groups. It checks which folded
traces allow (1) with a four-cycle. For each trace and determinant
there is one folded conjugacy class. After fixing \(M\), the
possible \(A\)'s form a single orbit under conjugation by the
kernel of folding. The following are the representatives \(b_0\)
before central adjustments.

| \(b_0\) | Word for \(M\) | \(\operatorname{tr} A\) | Number of \(A\)'s | \(\mathcal D(b_0)\) |
|---|---|---|---:|---|
| \(c a B\) | \(a a B\) | \(1+i\) | 2 | \(i\) |
| \(b c A B a\) | \(a\) | 0 | 4 | \(i\) |
| \(c a b\) | \(a a b\) | \(-1+i\) | 2 | 1 |
| \(c a b A b\) | \(a a b A b\) | 0 | 4 | 1 |

So we can assume the two linear parts agree with those of the
listed \(b_0\). The possible rows \(z\) are the row of \(b_0\)
plus \(\Lambda=(1-i)\mathbb Z[i]^2\), by right multiplication
by translations in the kernel of folding. Conjugation by a
translation changes \(z\) by \(t(A-I)\) with \(t\in\Lambda\).
Conjugation by \(Z=(ab)^3\) rotates \(z\) by \(-i\), preserving
\(A,M\). Once \(z\) agrees too, the only ambiguity is a power
of \(F^2\) by the group theorem, since the fold is fixed.

## Resolving translations and the central integer

**Trace zero for \(A\).** Here \(\det(I-A)=1+i^w\) has norm two.
Thus translation conjugation leaves two possibilities, since
\([\Lambda:\Lambda(A-I)]=2\). The rotation by \(-i\) exchanges
them. Otherwise \((-i-1)z\in\Lambda(A-I)\) would imply
\(z\in\mathbb Z[i]^2(A-I)\). Modulo \(1-i\) we have \(A^2=I\)
as \(A\) is a two-dimensional matrix of trace zero and determinant
one there. Then \(z(A+I)=0\), making \(B(i)^2=I\) modulo
\(1-i\). This contradicts the faithful permutation action of a
four-cycle in that reduction. After choosing \(z\) as for \(b_0\),
equations (2),(3) give \(j=0\) at writhe one or three,
and \(j=-2\) at writhe \(-5\).

**The row \(c a b\).** Here
\[
           A=\begin{pmatrix}i&0\\1&-1\end{pmatrix},
           \qquad z_0=(-i,i).
\]
The invariant \(2z_1+z_2\bmod 4\) classifies translations up to
translation conjugation. It is unchanged since \(t(A-I)\)
changes the sum by \(2(i-1)t_1\), divisible by four. The eight
residues prime to \(1-i\) are attained by varying \(z_2\) in
its coset, and the index is \(|\det(I-A)|^2=8\).
Rotation acts freely on these eight residues, leaving two orbits.

Write \(x=c a^{-1},\ y=b x b^{-1}\) in group expressions and
\(P=x y^{-1}x y\). Its linear part is identity and its row
is \((0,1-i)\). Representatives for the two orbits are \(b_0\)
and \(b_0 P\), with sums \(-i,1-2i\). The script checks
\(\mathcal D(b_0 P)=-3\). Central adjustments change this
by multiples of eight, so neither \(1\) nor \(-7\) is possible
in that orbit. The first orbit gives \(j=0,-1\) respectively.

**The row \(c a B\).** Now
\[
           A=\begin{pmatrix}i&0\\i&1\end{pmatrix},
           \qquad z_0=(1,-i).
\]
Translation conjugation leaves \(z_2\) unchanged. We show \(\mathcal D=i\) forces \(|z_2|^2=1\).

Use the variable basis \(e_1,e_2,(1,1-y,1-y+y^2)^t\).
The invariant [Burau form](four-strand-burau-lattice.md) in
this basis is block diagonal, with entries
\[
 G_2=\begin{pmatrix}1-y&-1\\y&1-y\end{pmatrix},\qquad
 r=(1-y)(1+y^2)\overline{(1-y+y^2)} .
\]
The bar sends \(y\) to \(y^{-1}\). If the upper right column
of the matrix of the braid in this basis is \(b(y)\), form
invariance and \(b(i)=0,\ r(i)=0\) give
\[
              \dot b=-\dot r A G_2(i)^{-1} z^*,\qquad
              \dot r=-2(1-i)i.
\]
Indeed \(A^* G_2(i) A=G_2(i)\).
Here \(\det(I-A)=0\), so differentiating the block determinant gives
\[
  \dot D=-z\operatorname{adj}(I-A)\dot b
    =\dot r z\operatorname{adj}(I-A)G_2(i)^{-1} z^*
    =\dot r |z_2|^2 .
\]
The middle equality uses \(\operatorname{adj}(I-A)A=\operatorname{adj}(I-A)\).
The last follows by multiplying the two displayed matrices, giving
\(\operatorname{diag}(0,1)\) for the product of adjugate and inverse.
This proves the claim.

Rotate the Gaussian unit \(z_2\) to \(-i\). Translation conjugation
then adjusts \(z_1\) arbitrarily within its coset. The central
ambiguity is now removed by conjugation too. In group notation
let \(L=x^{-1}y^2x^{-1}\) and \(h=L P Z^{-1} P Z\).
The certificate checks \(h\) has row \((-1+i,2)\) with identity
linear part, and \([h,b_0]\) has standard matrix identity and
fixed-line derivative \(-8v\). Thus \([h,b_0]=F^{-2}\) in
\(\Gamma_4\), so all the powers left by (3) are conjugate here.

This proves necessity. The four-cycle and both tests for every
listed representative follow from the same tables and (3), proving
the converse for these tests.

## A single end run modulo fourth powers

This consequence only needs the generator formula for fourth
powers, independently of the presentation and orbit calculations.
Suppose the image is conjugate to \(g c^n\) in \(\Gamma_4\),
with \(g\) on the first three strands. Since the permutation is
a four-cycle, \(n\) is odd. Reduce to \(n=\pm1\).
Take writhe \(w=3\) or \(-5\). Both (1) and (2) descend directly
by \(B(a^4)=I+(1+y+y^2+y^3)(B(a)-I)\) and the fixed vector
argument. Write \(\tau\) for the two-dimensional trace of \(g\)
at \(i\). By [end interpolation](four-strand-power-quotient.md#eliminating-the-unknown-three-braid),
(1) becomes
\[
                        (1+i^n)\tau=-1+i.
\]
Thus \(\tau=i\) for \(n=1\), or \(\tau=-1\) for \(n=-1\).

Write \(D_g\) for the determinant of identity minus the
two-dimensional Burau matrix of \(g\). Directly,
\[
      D_{g c^n}(y)=(-y)^{(n-1)/2}
                 \frac{(1-y)(1+y^2)}{1-y+y^2}\,D_g(y).
\]
For example, the matrix of \(g\) fixes \(k=(1,1-y,1-y+y^2)^t\)
and is block upper triangular with bottom row \((0,0,1)\).
Before multiplying by \(c^n\) the adjugate of identity minus
this matrix is \(D_g\, k e_3^t/(1-y+y^2)\) by block expansion.
The rank-one update from \(c^n-I\) gives the formula since
\(e_3^t(I-B(c))k=(1-y)(1+y^2)\) and
\(I-B(c^{-1})=(-y)^{-1}(I-B(c))\).

The folded determinant of \(g\) is \(i^{w-n}\).
As \(1-i+i^2=-i\), differentiation yields
\[
  \mathcal D=(-i)^{(n-1)/2}
               \frac{1-\tau+i^{w-n}}{-i}
                 =\begin{cases}1&n=1,\\-3&n=-1.\end{cases}
\]
Neither value gives \(-7\). At writhe three only \(n=1\)
gives the required value. Mirroring handles the other signs.

In particular, at absolute writhe five every end generator must
occur in at least two runs with exponents nonzero modulo four,
in every representative. Together with the
[cube obstruction](four-strand-cube-derivative.md) and the other
[power quotient tests](four-strand-power-quotient.md), a two-run
counterexample there must have absolute exponents **two and one**.
The [fifth-root argument](four-strand-fifth-classes.md) eliminates
even that last case, and applies modulo all conjugates of fifth powers.

## A second proof in Lean via colorings

The [Lean obstruction](../Proofs/FourStrandFourthObstruction.lean)
proves the two-run fourth-power conclusions from the knot and Jones
coefficient predicates, for both signs of each writhe. It also
allows any word with the same linear coloring action at the root
as \(g c^n h\) for three-braids \(g,h\), with the corresponding
writhe congruence in the writhe-three test. This proof uses neither
the quotient presentation nor the conjugacy classification above.

In detail, [specialization](../Proofs/FourStrandColorSpecialization.lean)
transfers the Laurent formula for the determinant \(D_{\rm col}\)
of the three fixed-color equations to any commutative ring.
At \(t=-i\) its required values for \(w=5,-5\) are \(7i,-7\),
respectively. The [single-run identity](../Proofs/FourStrandColorRun.lean)
with \(m\) the two-dimensional matrix of \(gh\) gives
\[
        (1+t+t^2)D_{\rm col}=[n]_{-t}(1-\operatorname{tr}m+\det m).
\]
Here \([n]_i\) cycles through \(0,1,1+i,i\). The
[Gaussian norm proof](../Proofs/FourStrandFourthNorm.lean)
uses the energy \(|x-y|^2+|x-iy|^2\) preserved on each column
\((x,y)^t\) to bound both trace coordinates by two in absolute
value. The determinant is a Gaussian unit. Consequently neither
\(7\) nor \(7i\) is possible on the right, using parity for
the factor \(1+i\). At writhe three the wrong odd residue
would force trace three.

The declarations in namespace `Jones.TL₄.FourthRoot` are
`unitJones_no_single`, `unitJones_no_fourths`,
`unitJones_single_three` and `unitJones_fourths_three`.
All four new modules were replayed with `leanchecker`.
The axiom audits list only `propext`, `Classical.choice` and `Quot.sound`.

Run the exact checks with

```sh
python3 scripts/four-strand-fourth-group.py
python3 scripts/four-strand-fourth-classes.py
```
