# A sharp determinant bound from the two sign classes

**Theorem (paper).** Let a knot diagram of Seifert genus \(g>0\)
have linearly independent distinct nonzero rows of the binary
interlacement matrix and nonzero signed totals \(2n_i\) on their
classes. Take the graph with adjacency matrix **inverse** to the
interlacement matrix on one representative of each class. If each
vertex \(i\) has at most \(2|n_i|\) neighbors of its own sign, then
\[
                        |V_K(-1)|\ \ge\ 2g+1 .                  \tag{1}
\]
Equality occurs in every genus. There is no bound on the number
of opposite-sign neighbors. In particular (1) holds whenever each
sign induces a union of paths and cycles.

Write \(p,q\) for the numbers of positive and negative classes.
A component of either induced graph is called tight if every
vertex in it attains its degree bound. Let \(s\) be the total
number of tight components. We will prove the stronger bound
\[
                 |V_K(-1)|\ \ge\ (p-s+1)(q-s+1).              \tag{2}
\]
For example, if each sign induces a forest and the local degree
bound holds, the right side is \((p+1)(q+1)\).

The method also gives a qualitative test with no degree condition.
If both sign matrices below are Gram matrices of integral vectors
in the ordinary Euclidean inner product, then \(|V_K(-1)|>1\).
The matrices can be singular. This strengthens the
[semidefinite criterion](jones-independent-lattices.md) for this
class, and uses no bound on the genus.

For a [symmetrized Seifert matrix](jones-seifert-squares.md)
the same counting method gives sharp bounds without the
independence hypothesis. The degree condition is then imposed
directly on the matrix, with different extremal values.

## A sum of integer squares

Recall the [two-tree determinant formula](jones-independent-signs.md#the-determinant-test-at-any-genus).
We have \(p+q=2g\). In sign order, the integral matrix is
\[
 M=\begin{pmatrix}X&H\\H^t&-Y\end{pmatrix},\qquad
                   \det M=(-1)^g V_K(-1).
\]
Each of \(X,Y\) has positive even diagonal \(2|n_i|\) and signed
unit entries on the same-sign edges. The graph is bipartite with
two colors of size \(g\). In color order the rectangular matrix
of signed edges comes from exchanging edges between two spanning
trees. Its minors are \(0,\pm1\), and its reduction modulo two is
invertible. In particular \(\det M\) is odd.

First suppose \(X=A^tA,\ Y=B^tB\) for integer matrices \(A,B\)
of any heights. If \(I,J\) select rows of \(A,B\), put
\[
                 L_{I,J}=
                 \begin{pmatrix}H&A_I^t\\-B_J&0\end{pmatrix}.
\]
Then
\[
 |V_K(-1)|=\sum_{k=0}^{\min(p,q)}
      \ \sum_{\substack{|I|=p-k\\ |J|=q-k}} \det(L_{I,J})^2 .   \tag{3}
\]
To see this take the determinant of
\[
 \begin{pmatrix}
 0&H&A^t&0\\
 -H^t&0&0&B^t\\
 -A&0&1&0\\
 0&-B&0&1
 \end{pmatrix}
\]
with identity matrices in the last two diagonal blocks. Taking
their Schur complement gives \((-1)^q\det M\). Alternatively,
expand in the diagonal ones. The principal submatrix of the
skew part left after selecting such ones keeps some row indices
\(I,J\) of the last two blocks and all the first two blocks.
Order the first block with the fourth and the second with the
third, giving off-diagonal blocks \(L_{I,J},-L_{I,J}^t\) and
zero diagonal blocks. This has determinant zero unless \(L_{I,J}\)
is square, when it gives its determinant squared. A nonzero
term also requires \(|I|\le p,\ |J|\le q\). This proves (3),
including the sign since the sum is positive.

## Finding and counting odd determinants

We use two linear algebra facts about (3).

**Smallest \(k\).** Work over any field in which some summand
has nonzero determinant. Write \(a=\dim\ker A,\ b=\dim\ker B\)
over this field. There is a nonzero summand with
\[
                                k\le a+b .                    \tag{4}
\]
Indeed take one with least \(k\). The selected rows in each
matrix are independent, and \(H\) pairs
\(U=\ker A_I,\ W=\ker B_J\) perfectly. These conditions also
suffice for invertibility. Both kernels have dimension \(k\),
and a vector of \(W\) pairing to zero with \(U\) would have
its image under \(H\) in the image of \(A_I^t\), producing
a kernel vector of \(L_{I,J}\).

The remaining rows of \(A,B\) restrict to spans of dimensions
\(k-a,k-b\) in \(U^*,W^*\). These two dual spaces have a
perfect pairing induced by the inverse of the one above.
If \(k>a+b\), the two spans cannot be orthogonal. Choose a
remaining row on each side with nonzero pairing. Adjoin them
both. Their kernels still pair perfectly, since the annihilator
of the first hyperplane in \(W\) is a line on which the second
row is nonzero. This decreases \(k\), a contradiction.

**Many odd terms.** If one summand has odd determinant at \(k\),
then at that same \(k\) there are at least
\[
                            (p-k+1)(q-k+1)                    \tag{5}
\]
odd determinants. In fact the sum of all rows of \(A\) is zero
modulo two, since each column has even squared norm. The same
holds for \(B\). For any selected row of \(A_I\), replace it by
the sum of all rows of \(A\). Expanding the vanishing determinant
modulo two, the original choice contributes one, and other
already selected rows give zero. Some unselected replacement
therefore gives an odd determinant. Different removed rows give
different index sets. Including the starting set gives at least
\(|I|+1\) choices for this fixed \(J\). For each, repeat with
\(B_J\). This proves (5), even when a selection is empty.

In particular, writing \(a_2,b_2\) for the two kernel dimensions
modulo two, (3) is odd so (4) and (5) give
\[
 |V_K(-1)|\ge (p-k+1)(q-k+1)
 \quad\text{for some } k\le\min(p,q,a_2+b_2).                 \tag{6}
\]

## Applying the degree condition

For each same-sign edge \(ij\) take the integral row
\(e_i\pm e_j\) with the sign prescribed by that block.
At vertex \(i\) add \(2|n_i|-\deg_{\rm same}(i)\) copies of
\(e_i\). The degree condition gives Gram matrices \(X,Y\)
as required. Over the binary field these rows force a kernel
vector to be constant on each component and zero wherever
there is an extra coordinate row. Thus \(a_2,b_2\) count the
tight components on each side and \(s=a_2+b_2\).

Each tight component has positive even degrees. Since the graph
is simple and bipartite it contains at least four vertices.
Also, in the binary reduction of its **square** sign matrix
the indicators of the two colors are independent kernel vectors,
by even degree. Invertibility of \(M\) requires the off-diagonal
block to be injective on the corresponding kernel on each
side. Consequently
\[
             4a_2\le p,\qquad 4b_2\le q,\qquad
             2a_2\le q,\qquad 2b_2\le p .
\]
Thus \(4s\le p+q\) and \(4s\le3\min(p,q)\).
Now (6) gives (2). If one side is empty, \(s=0\) and (1)
follows. Otherwise \(u=p-s,\ v=q-s\) are both positive, so
\[
 (u+1)(v+1)=2(u+v)+(u-1)(v-1)
                \ge 2(p+q-2s)\ge p+q .
\]
The determinant is odd and \(p+q=2g\) is even. This proves (1).

## Integral Gram matrices beyond the degree condition

Suppose only that the integral Gram factorizations exist.
If the sum in (3) is one, exactly one determinant is nonzero,
equal to \(\pm1\). By (5) this forces \(p=q=k>0\).

For either sign matrix of size \(m>0\) the real rank is
strictly greater than \(m/2\). Indeed the larger color gives
a positive diagonal submatrix. Equality could occur only for
equal color sizes with zero Schur complement. Writing the two
diagonal submatrices as \(D,E\) and the edge block as \(R'\),
this would require \(E=(R')^tD^{-1}R'\), hence
\[
                    (\det R')^2=\det D\det E\ge 2^m .
\]
But \(R'\) is a signed submatrix of the two-tree matrix up to
overall sign and has determinant of absolute value at most one.
Since the real rank of a Gram matrix is the rank of its factor,
\(\dim\ker A+\dim\ker B<k\) over the reals. This contradicts
(4) for the unique nonzero term.

For example, a three-leaf star with diagonals two violates the
degree condition. It still has an integral Gram representation
with center \(e_2-e_3\) and leaves \(e_1-e_2,\ e_3-e_4,\ e_3+e_4\),
after switching signs along the tree. Orthogonal direct sums
allow such components on either side in any number.

## Sharpness

Take a plane fan on vertices \(0,1,\ldots,g\) with the spokes
\(0i\) as one tree and the path \(0,1,\ldots,g\) as the other,
using a second copy of \(01\). The path uses the first spoke
and then successive pairs of spokes for its fundamental paths.
Thus the exchange graph is a path on \(2g\) vertices.

Here are details that realize the data by a knot. Use the medial
projection, marking the state of the spokes as \(E\) and its
complement as \(I\). Each state is one circle because each
selected graph is a tree. Orient the \(I\) circle. Switching
any one matching from \(I\) to \(E\) splits it into two circles,
since adding an edge to a tree creates one cycle and deleting
an edge disconnects it. Thus the two arcs at that site run
antiparallel when \(I\) is drawn as the through matching.
Indeed the other planar matching joins the end of each arc to
the beginning of the other, closing the two exterior intervals.

Insert two positive crossings at each site as an antiparallel
full twist. The actual matching stays \(I\), so there is one
knot component. Oriented smoothing gives \(E\) and one internal
circle per site. The Seifert graph consists of one exterior
vertex and \(2g\) independent two-edge cycles through the
internal vertices. Hence the diagram has genus \(g\), independent
labels of signed total two, and the indicated exchange graph
by the two-tree formula. Changing basis signs along the path
gives the tridiagonal matrix with diagonal two and adjacent
entries \(-1\). Its leading determinants satisfy
\(d_0=1,\ d_1=2,\ d_j=2d_{j-1}-d_{j-2}\), giving
\(d_{2g}=2g+1\).

## Verification

The [Lean module](../Proofs/JonesIndependentLabels.lean) checks
the dimension inequalities, the counting bound after (5), and
the tridiagonal recurrence. The determinant expansion, pairing
and diagram construction above are paper proofs.
