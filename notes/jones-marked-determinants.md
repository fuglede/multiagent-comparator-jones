# A symmetric matrix for all marked resolutions at minus one

Mark \(r\) disjoint balls on an arbitrary link diagram, each
meeting it in the horizontal pair of trivial arcs \(I\) in
chosen coordinates. Denote the other planar matching by \(E\).
At \(A=e^{\pi i/4}\) use the ordinary bracket with one circle
worth one, so that any additional circle costs zero. Substitute
\[
                            I+i z_j E
\]
in box \(j\). Remove a single common eighth-root phase from
the bracket to get the signed multiaffine polynomial \(D(z)\)
below. At integer \(z_j\) this is a determinant calculation
with arbitrary twists in the boxes. In particular its absolute
value at zero is the determinant of the original link.

**Theorem.** There are a symmetric integral matrix \(M\)
and integral columns \(w_j\) with
\[
                  D(z)=\det\left(M+\sum_j z_j w_j w_j^t\right).
                                                                    \tag{1}
\]
If the original link has determinant one, choose the overall
sign so \(D(0)=1\). There is then a symmetric **integral**
\(r\)-by-\(r\) matrix \(L\) such that
\[
                  D(z)=\det(I+\operatorname{diag}(z)L).         \tag{2}
\]
In particular all \(2^r\) signed resolutions are principal
minors of a single matrix. Write \(n_j=[z_j]D\) and
\(n_{jk}=[z_j z_k]D\). Then
\[
              n_j=L_{jj},\qquad n_j n_k-n_{jk}=L_{jk}^2.         \tag{3}
\]
Signs of individual off-diagonal entries can depend on choices.
The squares do not. This is the interaction term in the
[ordinary Jones calculation](jones-parallel-curvature.md).
There is no assumption on the tangle outside the balls.

## Proof by the signed checkerboard graph

Draw the boxes as four-valent vertices. One can take a
connected projection by introducing Reidemeister II pairs
away from the boxes, which preserves every bracket in the
calculation. Alternatively a disconnected projection gives
the zero polynomial. Checkerboard-color the complementary
regions and use the connected plane graph on the black
regions, one edge for each vertex of the projection. Loops
and multiple edges are allowed. The selected smoothing of
an edge is the one connecting the two black sectors.

For a set of selected edges the state circles bound a thin
regular neighborhood of the spanning subgraph including
all the vertices. A single circle occurs exactly for a
spanning tree. Indeed a planar surface with one boundary
component here is a disk. These are precisely the states
that contribute.

For an ordinary crossing factor out the coefficient of the
unselected smoothing. The ratio for selection is \(i\) or
\(-i\), since \(A^2=i\). All trees have the same size, so
remove one \(i\) per tree edge. The ordinary edge weights are
now \(+1\) or \(-1\). At a marked box there are two cases.

* If \(E\) selects the edge, its weight is \(z_j\).
* If \(I\) selects the edge, factor out \(i z_j\). After
  the common \(i\) per tree edge its weight is \(-1/z_j\).
  Keep the outside factor \(z_j\) in the real polynomial.

In particular **the sign in the reciprocal weight is minus**.
It ensures that either chart has the same determinant sign in
the two-hole application below.

Delete a row from an oriented incidence matrix and use its
columns \(v_e\), taking zero for a loop. The weighted tree
polynomial is \(\det\sum_e a_e v_e v_e^t\) for the stated
weights \(a_e\). Indeed Cauchy–Binet gives the squares of the
maximal incidence minors. A cycle kills a minor by dependence,
and a tree gives absolute value one by removing leaves.

Write \(G\) for the contribution of the ordinary edges.
Let \(B\) have columns \(v_j\) at the reciprocal boxes \(J\).
Then \(D(z)\), up to a common sign, is
\[
 \det\begin{pmatrix}
 G+\sum_{j\notin J} z_j v_jv_j^t & B\\
 B^t & \operatorname{diag}(z_j:j\in J)
 \end{pmatrix}.                                                  \tag{4}
\]
Take the Schur complement of the lower block over the
rational function field. This gives exactly the reciprocal
weights and their outside factors, hence the identity holds
as polynomials even at zero. This proves (1) with \(w_j\)
either an extended incidence column or a coordinate vector.
One can change the overall sign by adjoining a block \((-1)\)
with zero entries appended to all \(w_j\).

When \(M\) is unimodular take \(L=W^t M^{-1}W\), with columns
of \(W\) given by \(w_j\). The determinant identity
\(\det(I+AB)=\det(I+BA)\) gives (2). The principal minor
expansion gives (3).

## Two holes without a determinant hypothesis

For \(D(u,v)=a+bu+cv+duv\) one always has
\[
                        bc-ad\ \text{an integer square}.         \tag{5}
\]
In fact it equals \((w_1^t\operatorname{adj}(M)w_2)^2\).
For invertible \(M\), apply the same determinant identity to
\(D/\det M\) and multiply by \((\det M)^2\). For singular \(M\)
use \(M+\lambda I\) and set \(\lambda=0\) in the resulting
polynomial identity. In size zero the claim is immediate.

In particular this gives a paper answer to both image questions
for the spherical tangle matrix posed in
[Chung, Chapter 5, (1a) and (1b)](https://arxiv.org/pdf/math/0506004#page=90).
The setup is also in [Chung and Lin](https://arxiv.org/abs/math/0502176).
We give the argument in full without a priority claim.

Indeed remove two balls and regard the diagram between them as
a transfer from the first boundary to the second. In the
[classical columns](jones-arborescent-curvature.md#bracket-coordinates-at-determinant-one)
for coefficients of \(I,iE\), the transferred \((1,u)^t\)
is paired with \((1,v)^t\) by the exchange matrix at \(s=0\).
Thus the transfer matrix, up to simultaneous sign, is
\[
                         \begin{pmatrix}c&d\\a&b\end{pmatrix}.
\]
It has determinant (5). Equivalently, on each boundary use
the column of the two closures with the relative factor of
\(i\) making it integral. This is the same change of basis at
both ends, exchanging the order of the coordinates with a
possible fixed sign change. Indeed the horizontal and vertical
matchings close to the columns with just one nonzero entry,
a unit, in opposite positions. The transfer matrices are
therefore conjugate up to overall sign. The convention for
identifying the two boundary markings is the one in which
the product cylinder acts by the identity. The transfer is
determined even projectively by testing the two basis columns
and their sum. For rank one, the value on the sum distinguishes
the relative sign of the nonzero columns as well.

Conversely, an integral matrix with square determinant and
nonzero content \(g\) has Smith form
\(\operatorname{diag}(g,g n^2)\), \(n\ge0\). The left and right
operations can be chosen in \(SL_2(\mathbb Z)\). For positive
determinant correct two negative signs of the determinants
of the operations by reflecting the same coordinate on both
sides of the diagonal. In rank one one can reflect the zero
coordinate independently. Boundary rotations and twists
generate those operations at either end. To realize content
one, add a rational tangle of classical column \((n,1)^t\)
horizontally. By the sum rule the matrix is
\[
                          \begin{pmatrix}n&0\\1&n\end{pmatrix}.
\]
It has the required primitive Smith form. To multiply by \(g\),
tie into a short arc a link of determinant \(g\) cut on one
component, for instance the closure of a two-strand braid with
\(g\) crossings. The one-string bracket scalar is the bracket
of its closure with one circle worth one. This construction
allows closed components as in the spherical tangle question.
An extra disjoint trivial circle realizes the zero matrix.
This proves the image description.
