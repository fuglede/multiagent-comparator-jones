# Rational tangles have full fusion support away from the reference slope

Take four boundary points in cyclic order with the same positive
color \(n\), meaning the Jones–Wenzl projector on \(n\) strands.
In the generic bracket space take the usual basis \(v_i\) joining
the pairs \(12,34\) through color \(2i\), \(0\le i\le n\).
Thus \(v_0\) is proportional to the pair of elementary caps.

**Theorem.** For a rational tangle \(T\) on the four points
there is the following dichotomy.

* For the elementary pairing \(12,34\) **up to isotopy rel
  boundary**, its vector is supported at 0.
* For every other rational tangle, **all \(n+1\) fusion
  coefficients are nonzero**, even if its endpoint pairing
  is \(12,34\).

In fact the whole matrix of a three-point boundary braid in
this basis is either diagonal or has no zero entries. The
argument is at a generic parameter and gives no such assertion
at a fixed root of unity.

**Handcuff consequence.** Cut out a ball around the joining edge
and both vertices of a spatial handcuff graph, leaving two arcs
with the four ends ordered as above. If this tangle is rational,
the [graph bracket](jones-handcuff.md) vanishes if and only if
the graph is split. Indeed the graph bracket pairs the exterior
vector at \(n=2\) with \(v_1\) up to nonzero factors, since the
joining edge has color two. The elementary cap tangle gives
a splitting sphere immediately. The converse follows by cutting
at the splitting sphere. Thus the rational case cannot produce
a counterexample, including **all** the pure four-strand braids
in the [eight-strand checks](jones-handcuff.md#small-independent-checks).
This also excludes tying arbitrary local knots on those edges.
Their color-two scalars are nonzero since crossing changes at
\(t=1\) preserve them up to a unit and the trivial scalar is 1.

## Degrees of the equal-color change of basis

Use \(t=A^{-4}\), and take degree to mean exponent of the leading
term at \(t=\infty\), allowing fractional degrees. The quantum
integer \([a]\) has degree \((a-1)/2\) for \(a>0\). Write
\([a]!\) for its factorial with \([0]!=1\).

Normalize the two tree bases, for \(12,34\) and for \(23,41\),
to be orthonormal under reflected bilinear gluing (no parameter
inversion). Uniform normalization of the whole gluing form is
immaterial. Let \(S_{ij}\) be the matrix of the second basis in
the first one. We will use
\[
  2\deg S_{ij} =
             d(i,j)=
   \begin{cases}
        i+j-n          & i+j\le n,\\
        -(i+j-n)^2     & i+j\ge n .
   \end{cases}                                                    \tag{1}
\]
In particular no entry vanishes.

Here are the input formulas and the computation. By the
[trihedron, tetrahedron and half-twist formulas of Masbaum
and Vogel, Theorems 1–3](https://msp.org/pjm/1994/164-2/pjm-v164-n2-p07-s.pdf#page=5),
the overlap, up to a constant sign or choice of square root, is
\[
 \prod_{k=i,j}\frac{\sqrt{[2k+1]}\,[n-k]![k]!^2}{[n+k+1]!}
 \sum_{z=\max(n+i,n+j)}^{\min(2n,n+i+j)}
 \frac{(-1)^z[z+1]!}
 {[z-n-i]!^2[z-n-j]!^2[2n-z]![n+i+j-z]!^2}.                     \tag{2}
\]
Use the two factors with repetition. To see the normalization,
the pairing of the two trees is the tetrahedron with four edges
\(n\) and opposite edges \(2i,2j\). Its vertex half-sums are
\(n+i,n+i,n+j,n+j\) and the opposite-pair sums in the denominator
are \(2n,n+i+j,n+i+j\). A tree of index \(k\) has squared norm
the square of the trihedron \((n,n,2k)\) divided by \([2k+1]\),
by gluing across its middle edge. Dividing by the two norms
leaves (2).

In four times the degree a factorial contributes \(f(a)=a(a-1)\).
For consecutive summands the increase from \(z-1\) to \(z\) in
this scale is
\[
                 8+4(2n-z)+8(n+i+j-z)>0 .
\]
Thus only the last term leads. Substitute \(z=n+i+j\) or
\(z=2n\) according to the smaller upper bound and add
\(2k+f(n-k)+2f(k)-f(n+k+1)\) for each of the two prefactors.
The result is \(2d(i,j)\), proving (1).

## Reducing the boundary braid

By rationality the tangle is a boundary homeomorphism applied
to the elementary caps. We can use an orientation-preserving
one fixing point 4. Indeed a reflection preserving the caps
corrects orientation, and the stabilizer can interchange the
caps and swap either pair. After fixing a small disk about
point 4 this is a braid on three points. One can see this by
isotoping the homeomorphism of the complementary disk rel
boundary to identity while tracking its marked points.

Put \(a=\sigma_1,\ b=\sigma_2,\ J=aba=bab\). The element
\(J^2\) twists all three points and acts trivially on the
unframed sphere tangle since the complementary disk has only
one point. On the bracket space it is scalar, since the total
color of the three points is forced to be \(n\) by the fourth.
Write \(R\) for the action of \(a\). It is diagonal in the
first basis, and up to a common factor its eigenvalues have
degrees
\[
                               -i(i+1)/2.
\]
This follows from the half-twist formula, choosing the braid
sign accordingly. They are distinct. The analogous eigenbasis
for \(b\) is the second tree basis. Since \(JaJ^{-1}=b\),
the matrix of \(J\) is \(S D\) for a nonsingular diagonal \(D\).
The degrees of the diagonal factors are all the same. In fact
\(J^2=cI\) gives \(S D=c D^{-1} S^t\) by orthogonality.
Compare diagonal entries and use \(S_{ii}\ne0\) to obtain
\(D_{ii}^2=c\). We may therefore take the degrees of the \(J\)
entries to be (1) up to a common shift.

Modulo the center, \(a,J\) generate since \(b=a^{-1}Ja^{-1}\).
Also
\[
                J^2=1,\qquad J a^{\pm1} J=a^{\mp1}J a^{\mp1}
\]
in this quotient, by the braid relation. Write a word with the
least number of \(J\)'s. Every power of \(a\) strictly between
two \(J\)'s has absolute exponent at least two by these identities.
This needs no sign restriction and no normal form uniqueness.
With no \(J\) the word is diagonal and preserves the elementary
caps up to unframed isotopy.

## One leading term in every entry

Suppose there is at least one \(J\). Drop the outer powers of
\(R\), since they just scale rows and columns. Compute any entry
of
\[
                     J R^{m_1} J \cdots R^{m_l} J ,
                         \qquad |m_i|\ge2 .
\]
For \(l=0\) this is covered by (1). In general, hold the two
outer indices fixed, choose the \(l\) intermediate indices,
and sum over paths. Twice the degree of a path is, up to a
common constant, the sum of \(d\) over consecutive indices
minus \(\sum_j m_j i_j(i_j+1)\).

For \(1\le i\le n\), (1) gives uniformly in \(0\le h\le n\)
\[
                 1-2i\le d(i,h)-d(i-1,h)\le1 .
\]
Thus raising one index from \(i-1\) to \(i\), with both neighbors
fixed, changes the score by a number between
\(2-4i-2m i\) and \(2-2m i\). It is strictly negative if
\(m\ge2\) and strictly positive if \(m\le-2\). The unique
maximizer sets each internal index independently to 0 at a
positive power and \(n\) at a negative power. Its summand is
nonzero by (1) and cannot cancel. This proves the theorem.

The [Lean module](../Proofs/JonesFusionDegree.lean) checks the
factorial difference, the two closed forms for the top degree,
and the strict path comparison for lists of any length
(theorem **Jones.FusionDegree.unique_max**). It treats the
skein identities and braid-to-score interpretation as inputs.
No evaluation of a collection of rational tangles is needed.
