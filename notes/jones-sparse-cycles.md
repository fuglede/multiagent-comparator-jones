# Jones detection with a triangle-free graph on the positive pairs

**Theorem (paper).** Suppose every negative crossing of a
knot diagram interlaces exactly two crossings, both positive.
Use these two neighbors as a pair, identifying repeated pairs.
Join pairs when their members interlace. If the resulting
simple graph \(G\) has **no triangle**, the Jones polynomial
detects the unknot. One can exchange the two signs throughout.

This includes graphs with arbitrarily many independent cycles.
The [two-derivative comparison](jones-sparse-negative.md)
forces a single cycle at most in any surviving connected
component. We sum the Jones polynomial on that graph using
two-dimensional matrices. This gives both a fourth-order
obstruction and examples for which the first difference from
one has arbitrarily high order at \(t=1\).
With [one triangle](jones-sparse-triangle.md) and no edges
among the positives outside the pairs, the first five
derivatives suffice on each reduced connected summand.

## The reduced diagrams and the answer

Use [geometric erasures](jones-seifert-flow.md#simplifying-the-actual-knot)
and separate connected components of the interlacement graph
as in the [reduction](jones-sparse-negative.md#the-remaining-graphs).
The hypothesis persists, since the positive member of any
erased opposite-sign pair has no negative neighbors.
Jones one implies Jones one for each summand. Positive
components are handled by counting edges and triples in
\(v_3\). On a remaining connected component assume \(v_2=v_3=0\),
as is necessary for Jones one. The reduction gives the following
complete description.

* Each vertex \(i\) of \(G\) represents a pair \(H_i\)
  of positive crossings. Its members interlace if
  \(\chi_i=1\), and do not if \(\chi_i=0\). There are \(b_i>0\)
  negatives with neighborhood \(H_i\).
* Each edge \(ij\) gives all four interlacements between the
  pairs. It also carries \(a_{ij}\ge0\) additional positives
  with neighborhood \(H_i\cup H_j\). There are no other
  crossings or interlacements.
* Either \(G\) is a tree with one marked root, or it has
  a single cycle of length \(r\ge4\). Put \(d_i=0\) at the
  root and \(d_i=-2\) everywhere else, including on the cycle.
  Then
  \[
               b_i-\chi_i=d_i+\sum_{j\sim i}(2+a_{ij}).          \tag{1}
  \]

Every nonzero \(a_e\) is odd. Using \(t=e^h\), the result is
\[
 [h^4]V_K(e^h)
   =\frac34\sum_{e:\,a_e>0}(a_e^2-1)
       +18\,{\bf1}_{\text{cycle of length four}}.                \tag{2}
\]
If all \(a_e\le1\), we have the following stronger conclusions.

* For a tree \(V_K=1\) identically and the knot is trivial.
* With one cycle,
  \[
            V_K(e^h)=1+\big(2^r+2(-1)^r\big)h^r+O(h^{r+1}).      \tag{3}
  \]

Thus no length or sign choices remain to test. We prove
the polynomial identities first and the knot assertion last.

## Summing out one coordinate per pair

Use the [binary formula](jones-seifert-flow.md#the-formula)
with \(X=-t,\ q=2-X-X^{-1}\). In the
[basis of crossing labels](jones-checkerboard-lift.md#construction-from-the-crossing-word)
given by one member of \(H_i\) and one of its negatives
for each \(i\), denote the coordinates by \(\alpha_i,\beta_i\)
respectively. These letters also denote their values on a
vector. In this basis the interlacement submatrix and its
inverse over \(\mathbb F_2\) are
\[
        \begin{pmatrix}G&I\\I&0\end{pmatrix},\qquad
        \begin{pmatrix}0&I\\I&G\end{pmatrix}.
\]
The labels are \(\alpha_i,\alpha_i+\chi_i\beta_i\) on \(H_i\),
\(\beta_i\) on its negatives, and \(\beta_i+\beta_j\) on the
\(a_{ij}\) additional positives. Add the outer products of
all labels to the inverse matrix to obtain the alternating
form \(\Omega\). Its only possible edges are
\[
     \Omega_{\alpha_i\beta_i}=1+\chi_i,\qquad
     \Omega_{\beta_i\beta_j}=1+a_{ij}\quad(ij\in E(G)).
\]

Recall the [auxiliary bipartite graph](jones-checkerboard-lift.md#why-a-signing-exists)
on the coordinates with edges of \(\Omega\) and each nonbasis
crossing joined to the coordinates in its label. A positive
\(a_{ij}\) puts \(\beta_i,\beta_j\) on the same side, so
\(1+a_{ij}=0\) in the binary field. For \(a_{ij}=0\) they
are on opposite sides. In particular there are evenly many
edges with \(a_e=0\) on any cycle.

The binary sum has the following useful interpretation.
First take \(q=2^k\) for any integer \(k\ge3\), evaluating
at either root \(X\) of \(2-X-X^{-1}=q\). Sum over colors
in \(\mathbb F_2^k\) on all coordinates.

1. For a label of signed total \(m\), give weight one if
   the sum of its colors is zero, and \(X^m\) otherwise.
2. On each edge of \(\Omega\) give weight
   \((-1)^{x\cdot y}\) for its two colors.
3. Divide by \(q^{|V(G)|}\), since the genus is \(|V(G)|\).

Indeed expand each label weight as
\(X^m+(1-X^m){\bf1}_{\text{sum zero}}\).
The selected equations cut out a binary subspace \(U\)
on each bit. Each equation uses only one side of the
bipartition. Thus \(U\) splits across the two sides,
and the sign on one bit is the character of the bilinear
pairing between the sides. Summing first over one side
gives zero off the annihilator, and the size of that side
on it. The two sums together give
\(2^{\dim U-\operatorname{rank}(\Omega|_U)/2}\).
Taking \(k\) bits gives exactly the power of \(q\) in the
binary formula. The resulting rational identities hold
for formal \(X\), by the infinite set of evaluations.

Set
\[
 C=\frac{1-X^2}{q},\qquad H=C+X^2,\qquad H+(q-1)C=1.
\]
At fixed \(\beta_i=y\), sum over \(\alpha_i\) and include
one factor \(1/q\). For \(\chi_i=0\) the two positives give
one at color zero and \(X^2\) elsewhere, with the character
of \(y\). This gives \(H\) if \(y=0\), \(C\) otherwise.
For \(\chi_i=1\) there is no character. The sum at zero is
again \(H\), and elsewhere it is
\((2X+(q-2)X^2)/q=XC\). Including the \(b_i\) negatives
leaves the vertex weight
\[
            H\quad(y=0),\qquad C X^{-(b_i-\chi_i)}\quad(y\ne0).
\]
The edge weight \(W_a(y,x)\) is \((-1)^{x\cdot y}\) for
\(a=0\), and \(X^a+(1-X^a){\bf1}_{x=y}\) for \(a>0\).

## Leaf and cycle matrices

Direct each tree toward its root, or toward the cycle and
then consistently around it. For the edge from a child of
color \(x\) to its parent of color \(y\) put
\[
  T_a(y,x)=X^{-(2+a){\bf1}_{y\ne0}} W_a(y,x)
       \begin{cases}H&x=0,\\ C X^{-a}&x\ne0.\end{cases}           \tag{4}
\]
Equation (1) shows that the product of these entries includes
all vertex weights except at a root. There the last weight
is \(H\) at zero and \(C\) elsewhere. Hence sum a branch by
multiplying the functions received from its children pointwise
and applying the matrix of the outgoing edge. The empty
product is one. At a root take the final weighted sum.
On a cycle take the trace of the product around the cycle,
including the diagonal matrix of the attached branch product
at each vertex.

Write \(e(y)={\bf1}_{y\ne0}\), \(B=(q-1)C\),
\(L=H(1-X^{-2})\), and
\[
 \epsilon_0=0,\qquad
 \epsilon_a=C X^{-2-a}(X^a+X^{-a}-X-X^{-1})\quad(a>0).
\]
On the span of \(1,e\) the matrix in that order is
\[
                 P_a=\begin{pmatrix}1&B\\
                           \epsilon_a&L+\epsilon_a\end{pmatrix}. \tag{5}
\]
Indeed the row sum at zero is one. At nonzero \(y\) the
zero-column entry is \(X^{-2}H\) in both cases. For the
row sum use \(\sum_{x\ne0}(-1)^{x\cdot y}=-1\) for the
character edge. For a positive length the row sum is
\[
 X^{-2-a}\big(HX^a+C(X^{-a}+q-2)\big)=1+\epsilon_a .
\]
This proves (5). The root sum on a function \(u+ve\)
is \(u+Bv\).

The complementary subspace of functions vanishing at zero
with sum zero has dimension \(q-2\). On it the matrix (4) is
\[
   C X^{-2} F\quad(a=0),\qquad
   M_a I=C X^{-2-2a}(1-X^a)I\quad(a>0),
\]
where \(F\) is the character matrix, preserving this subspace
with \(F^2=qI\). Pointwise multiplication by \(u+ve\) acts
here by \(u+v\). Thus the complementary trace on a cycle with
\(z\) zero lengths is
\[
     (q-2)(q C^2 X^{-4})^{z/2}
       \prod_{\substack{a>0\\\text{on cycle}}} M_a
       \prod_{i\text{ on cycle}}(u_i+v_i),                       \tag{6}
\]
using the branch products at cycle vertices. Here \(z\) is
even. This finishes the reduction to rational functions of
\(X\) independent of any choice of finite color space.

If all lengths are zero or one, all \(\epsilon_a=0\).
Every tree branch then gives the constant one, and a tree
has value one. On a cycle the answer is
\[
           1+L^r+(q-2)(q C^2 X^{-4})^{z/2}M_1^{r-z}.             \tag{7}
\]
At \(X=-e^h\) we have \(q=4+O(h^2)\),
\(C=-h/2+O(h^2)\), \(L=2h+O(h^2)\), and \(M_a=-h+O(h^2)\)
for every positive odd length. This proves (3).

## The fourth coefficient

For a positive odd \(a\),
\[
 \epsilon_a=-\tfrac12(a^2-1)h^3+O(h^4),\qquad
 B=-\tfrac32 h+O(h^2).
\]
For a branch ending in an outgoing edge \(f\), its function
\(u+ve\) at the parent has
\[
       u=1+B\sum_{j\text{ strictly below }f}\epsilon_{a_j}
             +O(h^5),\qquad v=\epsilon_{a_f}+O(h^4).
\]
Here the sum runs over all descendant edges, excluding \(f\).
Indeed multiplication adds the displayed corrections to
these accuracies since \(e^2=e\). Then (5) moves the child
\(v\) terms into \(u\) with factor \(B\), while \(L=O(h)\)
delays their contribution to the new \(v\). At the root we
therefore get \(1+B\sum_j\epsilon_{a_j}+O(h^5)\).

For a cycle, at each vertex \(i\) with outgoing edge \(f\)
the factor on the two-dimensional space is
\[
 P_{a_f}\begin{pmatrix}u_i&0\\v_i&u_i+v_i\end{pmatrix},
\]
where \(u_i+v_i e\) is the product over incoming branches
off the cycle. Its upper left entry is one plus \(B\) times
the sum of \(\epsilon\)'s over all those branches, up to
\(O(h^5)\). Its lower left entry is \(\epsilon_{a_f}+O(h^4)\),
its upper right is \(B+O(h^4)\) and its lower right is
\(L+O(h^3)\). In the trace expansion, staying in the first
coordinate gives all off-cycle corrections. Switching to
the second coordinate and back costs order at least four.
At order four the return must be immediate, giving exactly
\(B\epsilon_{a_f}\) for each cycle edge. Staying in the
second coordinate contributes \(16h^4\) if \(r=4\), zero
through order four otherwise. The complementary trace (6)
adds \(2h^4\) if \(r=4\) and vanishes to higher order otherwise.
This proves (2).

## Why a surviving tree is an unknot

Suppose now that \(G\) is a tree and each \(a_e\le1\).
The auxiliary graph used above, keeping a vertex for **each**
crossing, is itself a tree. On the \(\beta_i\)'s we have
\(G\) with the length-one edges subdivided once. The repeated
negative labels are leaves. For \(\chi_i=0\) the pair forms
a path of length two from \(\beta_i\) through \(\alpha_i\)
to the second copy of \(\alpha_i\). For \(\chi_i=1\) the
path runs through the extra crossing to \(\alpha_i\).

By the [checkerboard construction](jones-checkerboard-lift.md#why-a-signing-exists),
this is the fundamental graph of a spanning tree of the plane
checkerboard graph. To recall why, take a spanning forest on
the selected edges of the oriented state and extend to a
spanning tree with unselected edges, choosing the given
label basis as the forest together with the unselected
edges outside the tree. In the tree coordinates the non-tree
columns give exactly the incidences in the auxiliary graph.
Thus a tree edge and a non-tree edge are joined just when
the first belongs to the fundamental cycle of the second.

Here is the plane reduction in detail. Whenever a fundamental
graph is a tree on at least two vertices, take the neighbor
\(v\) of an endpoint of a longest path. It has at least one
leaf neighbor and at most one non-leaf neighbor. We can
suppose \(v\) is a tree edge of the plane graph, since
passing to the plane dual and the complementary spanning
tree exchanges the two parts of the fundamental graph.
Indeed the fundamental cuts become the dual fundamental cycles.

Every leaf neighbor is an edge parallel to \(v\). Take
\(v\) and all these parallel edges. Apart from them at
most one edge crosses the cut of the spanning tree at
\(v\). These parallel arcs divide the sphere into disks.
Choose a disk not containing the interior of that possible
extra edge. It is empty of the rest of the graph. To see
this, connectivity of the fundamental graph rules out
loops, bridges and separating vertices. At a separating
vertex the fundamental cycles would each be confined
to one part, disconnecting the fundamental graph.
Consequently any graph in the open disk must supply a
path through the disk between the endpoints of \(v\).
That path would cross the cut, which is impossible.

The empty disk gives an empty bigon of the medial diagram.
Delete one of its non-tree parallel edges. This just
deletes a leaf from the fundamental graph. On the diagram
merge the two tangle disks at the bigon by a sum up to
rotation, retaining the combined tangle at the surviving
edge. This is the [bigon reduction](jones-six-labels.md#why-only-the-octahedron-needs-a-new-argument).
It works in either checkerboard color. Starting with crossing
disks, every tangle obtained is arborescent. The last disk
has a rational closure, so the knot is arborescent. By
[arborescent detection](jones-arborescent-curvature.md)
and the polynomial identity for trees, it is the unknot.
This step is needed because the trace calculation alone
only proves constancy of the Jones polynomial.

## Examples in every order from four on

For \(r\ge4\), take a cycle on \(0,\ldots,r-1\).
For even \(r\) set all \(a_e=0\). For odd \(r\) take just
\(a_{0,r-1}=1\) and the other lengths zero. Set every
\(\chi_i=0\) and take \(b_i\) from (1).
Start the word with \(0,r-1\), then append \(i,i-1\)
for \(1\le i<r\) in order. This represents the cycle.
In the odd case surround the initial two visits by the
two visits of one new positive crossing. For each vertex
\(i\) of the cycle replace its first visit by
\[
             B_i\,u_i\,v_i\,\operatorname{reverse}(B_i)
\]
and its second by \(v_i\,u_i\), with \(B_i\) a list of
\(b_i\) new negatives and \(u_i,v_i\) positive. This
gives exactly the prescribed interlacements.

For planarity use the [idempotence test and surface construction](jones-sparse-negative.md#sharpness-and-verification).
Give both members of each pair the same diagonal bit.
Alternate the bits around the cycle across length-zero
edges and preserve them across the possible length-one
edge. Assign opposite bits to the negative neighbors of
each pair and to the extra positive at a length-one edge.
The degrees are even. The only odd common neighbor counts
are between members of different pairs across the length-one
edge, where the extra positive contributes one. Thus the
required diagonal exists and the words are classical.
The matrix proof uses only the displayed graph and (1)
and yields (3) directly. These knots agree with the unknot
through order \(r-1\) at one and fail precisely at order
\(r\).

There are \(4r\) crossings for even \(r\) and \(4r+3\) for
odd \(r\), with diagram genus \(r\). Compare the
[cycle of squares](jones-cycle-squares.md) and the
[linear construction with determinant one](jones-cycle-arcs.md).
Here no determinant condition is imposed.

## Verification

The [checker](../scripts/jones-sparse-cycles.py) accepts a
classical knot braid or a signed Gauss word. On a connected
summand it reports the order and leading coefficient of
\(V(e^h)-1\) when nonzero. After erasures it renumbers crossings
locally in each summand. It can return an inconclusive result
outside the triangle-free hypothesis.

~~~sh
python3 -S scripts/jones-sparse-cycles.py --self-test
python3 -S scripts/jones-sparse-cycles.py --gauss -1 -2 3 4 -2 -1 -5 6 7 -5 4 3 6 7
~~~

The second example is a two-vertex tree. The tests compare
against full binary state sums for small trees and cycles
with varying edge lengths and a cycle with a branch. They
also check (7) at four rational arguments and apply the graph
rule alone to the order-19 example.

[Lean](../Proofs/JonesSparseCycles.lean) checks the vertex
and row identities, branch multiplication and the trace
calculation on the two-dimensional space modulo \(h^5\).
The color model, expansions of the scalar entries,
interlacement arguments and topological proof are on paper.
