# Lower bounds on every arc pairing of a four-braid counterexample

Let \(B\) be the reduced Burau matrix of any **braid conjugate** of
a four-braid knot and form the integral Laurent polynomial
\[
        H(t)=(1+t)B_{11}-B_{21}=\sum_i h_i t^i .
\]
This pairs the first standard arc with its image. Varying the
conjugator allows every embedded arc between punctures. All statements
below use the [column convention](four-strand-trace-formula.md).

* **Any writhe, assuming four-strand Burau faithfulness.** In a
  counterexample, \(\sum_i h_i^2\ge2\) for every conjugate. Equality
  requires \(H=\pm t^d(1-t)\).
* **Writhe five, unconditionally.** Unit Jones requires
  \(\left|H(-1)\right|\ge22\) for every conjugate. In particular
  \(\sum_i h_i^2\ge22\) and \(\sum_i |h_i|\ge22\). The same holds
  at writhe minus five by mirroring.

These are paper proofs. The second uses a short integer certificate.
For a geometric condition at any writhe, the
[one-crossing results](four-strand-shared-crossing.md)
show unconditionally that every arc of a four-braid counterexample
has at least two interior intersections with its image.

## Detecting a signed monomial

Use the [Burau form](four-strand-burau-lattice.md) \(h=G/(1+t)\).
Let \(x=e_1,\ z=B e_1\) and write \(P,Q\) for their orthogonal
projectors, both lines having norm-one generators. The half twists
on the two arcs have matrices \(X=I-(1+t)P,\ Y=I-(1+t)Q\).
Since \(PQP=\lambda P,\ QPQ=\lambda Q\) with
\(\lambda=H^* H/((1+t)(1+t^{-1}))\), expansion gives
\[
            XYX-YXY=(1+t)t(1-H^*H)(P-Q).
\]
Thus \(H=0\) gives commuting half twists at matrix level, and a
signed monomial gives the braid relation. Under faithfulness as
claimed in [Bharathram, Birman and Brendle, v2](https://arxiv.org/abs/2607.05283v2),
the corresponding relations hold for the braids. The two half
twists are distinct since the endpoints cannot be preserved as a
set by a four-cycle. By [Bell–Margalit, Lemmas 4.8 and 4.9 and
the following remark](https://arxiv.org/pdf/math/0403145#page=12),
the arcs have disjoint interiors, with either zero or one shared
endpoint. Apply the [disjoint](four-strand-one-pair.md) or
[adjacent](four-strand-adjacent-arc.md) arc theorem to get an unknot.

For squared coefficient sum two, the only possibility is a pair
of signed monomials. They have opposite signs since
\(H(1)\in\{0,1,-1\}\) by the permutation representation.
If their exponent gap is \(d\ge2\), at \(t=e^{i\pi/d}\) the
absolute value is two. Yet \(|H|\le |1+t|\) on
\(|\arg t|\le\pi/2\) by Cauchy–Schwarz in the positive definite
arc and continuity at its ends. This proves the equality condition.

## The exact minimum at minus one

Let \(A\) denote the folded integral matrix at minus one. The
quotient by the radical has coordinates \((x_1-x_3,x_2)\),
so \(H(-1)=-A_{21}\). The folded action at minus one surjects
onto \(SL_2(\mathbb Z)\) since its two generators are elementary
shears. Hence the least possible absolute value over braid
conjugates is
\[
             \mu(A)=\min_{z\in\mathbb Z^2\ {\rm primitive}}
                              |\det[z,Az]| .
\]
For a hyperbolic fold, conjugate and remove a possible global sign
to write \(A\) as a positive word in
\[
         L=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
         D=\begin{pmatrix}1&0\\1&1\end{pmatrix}
\]
containing both letters. Then \(\mu(A)\) equals the smallest of
the **two off-diagonal entries over cyclic rotations at run boundaries**.

To see this, first allow cuts at individual letters. Coordinate
vectors attain the off-diagonal entries. For a vector with both
coordinates positive, move the first letter to the end and apply
its inverse to the vector, preserving the determinant. As long as
the result stays positive its coordinate sum decreases. It suffices
to treat the transition to a zero or negative coordinate. Interchange
coordinates and letters if necessary so the first letter is \(L\),
the vector is \((x,y)^t,\ 0<x\le y\), and \(A=L M\) with
\(M=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\).
Then
\[
    |\det[z,Az]|=y(ax+by)+(y-x)(cx+dy)
       \ \ge\ y^2\min(a+b,b+d).
\]
These two entries occur in \(ML\) and \(LM\). For a vector of
opposite signs, conjugate by \(\operatorname{diag}(1,-1)\)
and replace the matrix by its inverse. This preserves the absolute
determinant and gives the reversed positive word. Its rotations
have the same off-diagonal entries as the original rotations since
reversing a word interchanges the diagonal entries and fixes the
off-diagonal ones. A global vector sign is immaterial.

Finally a cut inside an \(L\)-run gives \(L^i M L^{p-i}\).
The lower left entry is constant and the upper right entry is
\(b+i d+(p-i)a+i(p-i)c\), concave in \(i\). Its minimum is at
an end. The same holds for \(D\) by interchanging coordinates.

## From a small off-diagonal entry to a short continuant

Write the consecutive run lengths as \(p_1,q_1,\ldots,p_j,q_j\)
starting with \(L\). The word matrix is the product of
\(\left(\begin{smallmatrix}n&1\\1&0\end{smallmatrix}\right)\)
over these \(2j\) lengths, by pairing consecutive factors. The
upper right entry is the continuant of the list omitting the last
length, and the lower left omits the first. Thus \(\mu\) is the
least continuant obtained by omitting one cyclic run and reading
the others in order. With \(K_{-1}=0,\ K_0=1\), the recurrence
is \(K_i=n_i K_{i-1}+K_{i-2}\).

Assume writhe five and unit Jones. The [folded signature and run
bound](four-strand-folded-signature.md) give \(j\ge3\),
center \(m=2,3\) and \(\sum(q_i-p_i)=6m-5\).
Suppose \(\mu\le21\). The all-ones value is the Fibonacci number
\(F_{2j}\) with \(F_1=F_2=1\), so only \(j=3,4\) are possible.
For five lengths the minimum is eight and increasing any length
by one adds at least three. Indeed the increments at all ones are
\(5,3,4,3,5\) and all coefficients are nonnegative. For seven
lengths the minimum is already 21. Thus for either size the sum
of the excesses over one in the retained lengths is at most four.

The omitted length must be a \(q_i\), since otherwise the excess
in the retained \(q\)'s is at least seven. The missing length
therefore equals \(1+(6m-5)\) plus the excess in the \(p\)'s
minus that in the retained \(q\)'s. For \(m=3\) this gives at most
18 and every retained run has length at most five, violating the
[second Alexander root bound](four-strand-alexander-roots.md).

For \(m=2\), rotate to omit the final \(q_j\). There are just
28 positive five-tuples and one seven-tuple with continuant at most
21. The [certificate](../scripts/four-strand-arc-pairing.py) builds
them by the recurrence, cutting off a prefix once its continuant
would exceed 21. It recovers \(q_j\) from the sum and applies the
[unitary arc test](four-strand-unitary-obstruction.md#the-folded-word-at-writhe-five).
For \(v=2\sin(\theta/2)\) the normalized trace \(2x\) is computed
in the basis \(I,F,G,FG\) with traces \(2,v,v,v^2-1\), by the
[two-letter recurrence](four-strand-alexander-roots.md#reproducing-the-arithmetic).
The sign is \((-1)^{m+1}=-1\). These identities are polynomial
in \(v\) and do not require \(v\) to be an Alexander root.

* Sixteen fail \(2x=1\) at \(v=1\).
* Eleven more give strictly positive cubic discriminant at \(v=4/5\).
* The last two give strictly positive discriminant at \(v=7/10\).

Run `python3 scripts/four-strand-arc-pairing.py` to check the counts.
This proves the bound, since \(\sum h_i^2\ge\sum |h_i|\ge|H(-1)|\).
