# Common divisors of crossing totals force vanishing traces

**Theorem (paper).** Start with any oriented knot diagram. Erase
isolated crossings and opposite pairs of equal interlacement rows
as in the [Gauss word reduction](jones-seifert-flow.md#simplifying-the-actual-knot)
until neither move applies. If this leaves the empty word the knot
is trivial. Otherwise each distinct nonzero row has a nonzero signed
writhe total \(m_i\). Use the Seifert genus \(g>0\) of this diagram.

Suppose all these totals are divisible by \(d\ge2\). The following
tests apply to **one knot**, with no assumption that its Jones
polynomial stays constant under twists.

1. If the smoothing opposite to the oriented smoothing at **every**
   crossing has more than one circle, then \(d^2\) divides
   \(V_K(-1)\).
2. Otherwise there is a bipartite graph on the labels, obtained
   from the checkerboard tree below. If \(d\ge3\), **one side of
   one connected component having a single sign excludes Jones
   one**. There is no condition on the signs on the other side,
   the degrees, the genus or the linear dependences of the labels.
3. For each component let \(H\) be its signed rectangular adjacency
   matrix below, and \(A,B\) the diagonal matrices of the totals
   divided by \(d\) on the row and column sides. If \(V_K=1\), then
   \[
        \operatorname{tr}\big((A H B H^t)^j\big)=0
                   \qquad(1\le j<d).                            \tag{1}
   \]
   For instance, for \(d=2\) the sum of the products of the two
   divided totals over the edges must vanish.
4. Keep just the labels with \(m_i/d\) odd. Repeatedly remove
   isolates and pairs of vertices with identical neighborhoods.
   If a graph with edges remains, **its rectangular binary rank
   must exceed \(d\)** for Jones one. This test can be applied
   separately to each component of the original graph.

In the one-circle case each component may use its **own** common
divisor, even when the totals over the whole diagram have gcd one.
The [inertia bound](#how-many-of-each-sign) below gives further
restrictions for mixed signs. For even totals the
[fourth Jones moment](jones-four-moments.md) combines the
second trace with weighted lengths of tree paths, giving
detection results even when the common divisor is just two.
The [derivative at \(\mathrm i\)](jones-at-i.md) gives further
tests on the graph of odd half-lengths in that case, including
trees, cycles and arbitrary numbers of parallel paths.

## The tree and its paths

Use the [checkerboard construction](jones-checkerboard-lift.md#why-a-signing-exists).
In the black plane graph let \(U\) be the edges selected by
the oriented smoothing and \(W\) its complement. Write \(s\)
for the number of vertices minus one. The number of circles in
the opposite state minus one is
\[
           b=s+|W|-2\operatorname{rank} W
             =\operatorname{nullity}_{\mathbb F_2}\Omega,
\]
by the boundary count and the intersection form on the full
connected ribbon surface in the [binary formula](jones-seifert-flow.md#the-space-and-the-two-forms).
It is even. By the [integral lift](jones-checkerboard-lift.md)
\[
     (-1)^g V_K(-1)=\det\left(Q+\sum_i m_i c_i c_i^t\right).
\]
The real rank of \(Q\) is its binary rank \(2g-b\), since its
off-diagonal block is totally unimodular. At least \(b\) columns
from the sum are needed in each nonzero term by multilinearity.
This proves divisibility by \(d^b\) when the divisor is global.

Now \(b=0\) says precisely that **\(W\) is a spanning tree**.
Then \(\operatorname{rank} U=g\), since the genus formula is
\(2g=2\operatorname{rank} U+|W|-s\). Normalize a reduced
oriented incidence matrix on the tree, giving \([I\ H]\) in
the order \(W,U\). Each column of \(H\) records the signed
tree path joining the endpoints of its edge. Each square
minor is \(0,\pm1\), by exchanging tree edges. Its support is
the bipartite graph we use, initially with all occurrences.

For an omitted set \(S\) of crossings in the binary formula,
let \(S_L=S\cap W,\ S_R=S\cap U\). The selected black edges
are \((W\setminus S_L)\cup S_R\). They have rank
\(|W|-|S_L|+\rho(S)\), where
\[
               \rho(S)=\operatorname{rank} H_{S_L,S_R}
\]
over either field. Thus the power of \(D\) in the state,
after division by \(D^g\), is \(-\rho(S)\) by the
[checkerboard state count](jones-checkerboard-lift.md#why-a-signing-exists).

One can read the same graph directly from the word. With binary
labels \(\lambda_i\), the symmetric adjacency matrix is
\[
                        (\lambda_i^t\Omega^{-1}\lambda_j)_{ij}.   \tag{2}
\]
Indeed the common kernel of the labels in \(S\) is the symplectic
orthogonal complement of the span of their images under
\(\Omega^{-1}\). The two spaces have the same radical. Thus the
state exponent is minus half the rank of (2) restricted to \(S\).
Taking sets of size two proves (2). The labels span, so identical
rows correspond exactly to identical labels, and isolates to zero
labels. Retain one representative per label, with its total
\(m_i\). The rank does not change on repeating a row or column,
and the two weights for a class are \(X^{m_i}\) and \(1-X^{m_i}\).
The resulting graph has neither isolates nor repeated rows or
columns. The signs in \(H\) may equivalently be obtained by the
[forest signing procedure](jones-checkerboard-lift.md#construction-from-the-crossing-word).

Two facts about this path description will be useful. Deleting
columns and contracting all unused tree edges still represents
any submatrix by paths in a tree. Also the complement of the
tree is a tree in the plane dual, and a tree exchange is valid
exactly when the dual exchange is valid. So the transpose
support has the same path description. In both directions one
may use any component separately.

## A polynomial with many prescribed roots

Use \(X=-t,\ D=2-X-X^{-1}\). Ranks add over components, so
the Jones polynomial factors with one factor per component,
\[
   \sum_S D^{-\rho(S)}\prod_{i\in S}(1-X^{m_i})
                            \prod_{i\notin S} X^{m_i}.          \tag{3}
\]
Every summand is Laurent integral since \(|S|\ge2\rho(S)\)
and \(D=-(1-X)^2/X\). If the product is one, each factor
is a signed monomial. If the component totals have a common
divisor \(d\ge2\), (3) is one to at least second order at a
nontrivial \(d\)-th root of unity. Indeed subtract one by
replacing \(D^{-\rho(S)}\) by \(D^{-\rho(S)}-1\). Every
surviving term has at least two vanishing factors there.
A signed monomial of value one and derivative zero at a
nonzero point is identically one.

Work on such a component, put \(n_i=m_i/d\), and set
\[
   a(y)=y+y^{-1}-2,\qquad [n]_y=(1-y^n)/(1-y).
\]
Define a polynomial in \(u\) over the Laurent ring in \(y\),
\[
 F(y,u)=\sum_S (yu)^{\rho(S)}(1-y)^{|S|-2\rho(S)}
                \prod_{i\in S}[n_i]_y\prod_{i\notin S}y^{n_i}.   \tag{4}
\]
It has degree at most \(r=\operatorname{rank} H\).
We have \(F(y,a(y))=1\), and (3) is
\(F(X^d,a(X^d)/D)\). This extends the
[independent-label lift](jones-independent-labels.md#a-formal-lift-of-the-ordinary-jones-expression)
to arbitrary dependencies and arbitrary common divisors.

If the factor is one, then \(F-1\) is divisible by the
**monic polynomial of degree \(d+1\)**
\[
       (u-a(y))\prod_{Z^d=y}
            \left(u-\frac{a(y)}{2-Z-Z^{-1}}\right).            \tag{5}
\]
In fact the roots are distinct over the function field.
Equality of two denominators would require equal or reciprocal
\(Z\)'s, and no denominator is identically one. They are all
roots by substitution. The apparent fractions in (5) are
\(-Z^{1-d}[d]_Z^2\). Thus the coefficients are Laurent in
a chosen \(d\)-th root, invariant under rotation by all
\(d\)-th roots of unity, hence Laurent in \(y\). Monic division
shows the quotient is Laurent as well. This last point lets us
specialize **with multiplicities** even when roots collide.

In particular, if \(r\le d\), then \(F\) must be identically
one in two independent variables. At \(y=1\) the divisor (5)
is \(u^d(u+d^2)\). At \(y=-1\) it still has degree \(d+1\).


## The traces and the one-sign theorem

At \(y=1\) only the nonsingular square submatrices survive in
(4). The square of each such determinant is one. Expanding in
principal minors and then using Cauchy–Binet gives
\[
           F(1,u)=\det(I+uC),\qquad C=A H B H^t .                 \tag{6}
\]
Here \(A,B\) have diagonal entries \(n_i\) on their respective
sides. In particular (3) at \(X=1\) is \(\det(I-d^2 C)\).
But (5) forces all coefficients of degrees \(1,\ldots,d-1\)
in (6) to vanish. Taking the formal logarithmic derivative, or
using Newton's identities, gives (1).

Suppose \(d\ge3\) and all the row weights have the same sign.
Then
\[
    0=\operatorname{tr}(C^2)
      =\sum_{i,k} n_i n_k \left(\sum_j n_j H_{ij}H_{kj}\right)^2 .
\]
Every coefficient outside the square is positive. Yet
\(H B H^t\) cannot be zero. Choose a column with maximal
support under inclusion. Its support is a nonempty path, and
any other path containing the first and last edges would
contain it all. There are no duplicate supports. Thus the
entry on these two edges is just the chosen column's weight
up to sign, nonzero. Use a diagonal entry for a path of one
edge. The same proof applies with sides exchanged by duality.
This proves the single-sign assertion.

## How many of each sign

Write \(k_L,k_R\) for the lesser of the positive and negative
counts on the respective sides. If the component factor is one,
then at least one of the following holds.

* \(C\) is nilpotent. Each of the positive and negative inertia
  indices of \(H B H^t\) is at most \(k_L\), and similarly
  for \(H^t A H\) and \(k_R\). In particular \(k_L+k_R\ge r\).
* \(C\) has at least \(d+1\) nonzero eigenvalues counted with
  multiplicity, and
  \[
                 \min(k_L,k_R)\ge \lfloor(d-1)/2\rfloor .
  \]

Indeed \(C\) is self-adjoint for the real symmetric form
\(A^{-1}\). If it is nilpotent, the matrices
\(H B H^t+t A^{-1}\) are nonsingular for every real \(t\ne0\).
Their inertias are those of \(t A^{-1}\) by letting
\(|t|\) tend to infinity on each half-line. At \(t=0\) each
index can only drop, proving the bound. On a complement to
\(\ker H^t\), restricting the larger sign space of \(B\) to
the image of \(H^t\) gives at least \(r-k_R\) dimensions of
that sign. This proves the sum bound.

In the other case (6) has degree at least \(d+1\) by (5).
There are at most \(k_L\) distinct eigenvalues in the open
upper half-plane. Eigenvectors for such eigenvalues span
a totally isotropic subspace for the Hermitian form with
matrix \(A^{-1}\), since no two eigenvalues there are conjugate.
Write \(h\) for their number. If \(2h+2<d\), take
\[
             p(z)=z^2\prod_{\operatorname{Im}\lambda>0}
                               (z-\lambda)(z-\bar\lambda)
\]
using the distinct eigenvalues. By (1),
\(\operatorname{tr} p(C)=0\), impossible if there is any
nonzero real eigenvalue since \(p\) is strictly positive
there. If only nonreal eigenvalues and zeros remain, the
first \(2h\) power sums force all nonzero multiplicities
to vanish by the Vandermonde determinant on the \(2h\)
distinct nonzero eigenvalues. Hence \(2k_L+2\ge d\).
Exchanging the sides preserves the nonzero spectrum with
multiplicity by the rectangular determinant identity. This
proves both assertions for the other side too.

In particular, for independent labels the whole rectangular
matrix is square invertible, and so is each component block.
Both weight matrices are invertible, so only the second
case is possible. Moreover each component has rank **strictly
larger** than its common divisor, since (6) has nonzero top
coefficient and \(F-1\) has the divisor (5).

## The odd divided totals

At \(y=-1\) the terms selecting any even \(n_i\) disappear.
Let \(G\) be the induced graph on the odd \(n_i\). Then
\[
             F(-1,u)=(-1)^{|G|}\sum_{S\subseteq V(G)}
                       (-2)^{|S|}(-u/4)^{\rho(S)},               \tag{7}
\]
where \(|G|\) counts vertices. Isolates can be discarded,
and so can two vertices with identical neighborhoods.
Selecting any nonempty part of such a pair has the same
rank effect and total weight \(-2-2+4=0\).

Suppose the remaining graph has edges, with rectangular rank
\(l>0\). Its full symmetric adjacency matrix has rank \(2l\).
Take the binary coordinate space modulo its radical. The
images of the coordinate vectors are distinct, nonzero and
span this \(2l\)-space. A subset has \(\rho(S)=l\) exactly
when its vectors span, since the quotient form is nondegenerate.
The [binary positivity lemma](jones-odd-rates.md#a-positive-integer-for-a-binary-configuration)
shows that the sum of \((-2)^{|S|}\) over such subsets is
\(4^l\) times a positive integer. So (7) has degree exactly
\(l\). Applying (5) at \(-1\) gives \(l\ge d+1\).

## A further rank test

If \(r\le d\), the identity \(F=1\) also forces a vanishing
[all-terminal reliability polynomial](jones-reliability.md#the-graph-of-active-labels)
on at least one side. In fact \(\rho(S)=r\) holds exactly
when the selected rows span the row space **and** the selected
columns span the column space. Thus, writing \(R_L,R_R\)
for the weighted spanning sums on the two configurations,
\[
                     a(y)^r [u^r] F(y,u)=R_L(y)R_R(y).
\]
The column matroid is graphic by the tree paths, since the
tree incidence matrix takes each column to its endpoint
difference. The row matroid is graphic by the dual tree.
Both graphs are simple by the absence of duplicate or zero
vectors. Consequently \(r\le d\) excludes Jones one whenever
both sides pass the reliability test, for instance **if
\(r\le4\)** or if both graphs are series-parallel.

## A determinant-one family

For every even \(d\ge2\) take the five-vertex path, with
totals in path order
\[
                  d,\quad d,\quad -d,\quad d,\quad d(1-d^2).
\]
For a realization, mark the cyclic word \(1213243545\) on a
circle. Draw the chords of the odd names inside and those
of the even names outside. Chords on each side are disjoint.
Along a thin strip about each chord bring its two marked
arcs close together as antiparallel strands. Insert a twist
of the indicated even signed length there. Each strand exits
on its original side after the even number of crossings.
The two visits read the crossings of that twist in reverse
orders. Thus each name gives a class of
equal rows, and the graph on representatives is the path.
Since all totals are even, \(\Omega=J\), and (2) is this
same interlacement graph.

Use names \(2,4\) for rows and \(1,5,3\) for columns.
A signing and its matrix in (6) are
\[
       H=\begin{pmatrix}1&0&1\\0&1&1\end{pmatrix},\qquad
       C=\begin{pmatrix}0&-1\\-1&-d^2\end{pmatrix}.
\]
Thus \(\det(I-d^2 C)=1\) for all these knots, while
\(\operatorname{tr}C=-d^2\ne0\). Already the first trace
distinguishes each polynomial from one.

## Checks and scope

The [checker](../scripts/jones-common-divisor.py) constructs
(2) and tests the divisibility, trace and odd-rank conditions
without summing states. Run it with `python3 -S scripts/jones-common-divisor.py --self-test`
for small comparisons with the binary Jones formula.
[Lean](../Proofs/JonesCommonDivisor.lean) checks specialization
identities and the deduction of the vanishing power sums from
the coefficient gap by Newton's identities. The graph, Laurent
division and linear algebra proofs are on paper.

These are sufficient tests for detection. A zero trace list
alone gives no criterion for the unknot, and the case of
primitive totals on a connected graph is outside the
common-divisor argument.
The [two lowest Laurent orders](jones-signed-flats.md)
give a separate test for one side of a single sign, including
cases with gcd one and two.
