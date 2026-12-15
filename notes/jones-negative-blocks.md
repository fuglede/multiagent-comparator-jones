# Negative crossing classes in different Seifert blocks

The [one-class calculation](jones-one-negative-class.md)
extends to arbitrarily many negative classes. Two issues arise.
Shortest cycles can intersect on a shared disk, and the next
Jones coefficient can vanish when all the active blocks have
three paths of particular lengths. We give an exact leading
term, an inequality for the next term and a **sharp determinant
bound** in this last case. The results are paper proofs.

## Hypotheses and statements

Take a knot diagram of Seifert genus \(g>0\) after erasing
isolated crossings and opposite pairs of equal interlacement
rows. Use the [binary formula](jones-seifert-flow.md) and
the cyclic blocks of the Seifert graph, meaning its maximal
nonseparable subgraphs of positive cycle rank. Suppose
**each block contains at most one negative class**. A class
consists of all crossings of one nonzero interlacement row,
and is contained in one block since every simple cycle using
one of them uses them all. Mirroring is allowed before the test.

For block \(i\) containing a negative class of size \(b_i\),
contract all but one of its negative edges. Delete the last
one and let \(k_i\) be the shortest distance between its
endpoints in the remaining positive graph of that block.
A loop gives distance zero. Count shortest vertex paths
ignoring parallel edges, and call this count \(p_i\). A
**shortest cycle** means the lift of such a path together
with the negative class, choosing one actual edge at each
step of the path. Recall that \(b_i+k_i\) is even.

Call a block active if \(b_i\ge k_i\). Impose the following
compatibility condition on the active blocks. At a shared
Seifert circle the sites of two shortest cycles in distinct
active blocks must never alternate. We require this for all
shortest choices. It is automatic for vertex-disjoint active
blocks. The [checker](../scripts/jones-negative-blocks.py)
uses distances to recover the possible pairs of sites at
a circle, without listing the paths.

**Theorem 1.** With these hypotheses the Jones polynomial
has lowest degree and corresponding coefficient
\[
   E=g-\sum_{\rm active}(b_i+1-k_i),\qquad
   [t^E]V_K=\prod_{\rm active}p_i .                             \tag{1}
\]
In particular Jones one requires \(E=0\) and a unique
shortest vertex path in every active block.

**Theorem 2.** Suppose in addition that each active block and
each block with \(k_i=b_i+2\) has just one shortest **edge**
path, counting parallel edges separately. If \(E=0\), then
\[
        [t]V_K\ \le\ -\#\{i:b_i>k_i\}.                          \tag{2}
\]
In particular if even one active class is strictly longer than
its return path, Jones one is impossible.

The only way Jones one can remain possible under these hypotheses
is if there are exactly \(g\) cyclic blocks, all active. Each is
a theta graph consisting of three paths between two trivalent
vertices. The negative path has length \(b_i\), the shorter
positive path has length \(b_i\) too, and the other positive
path has length at least \(b_i+2\).

**Theorem 3.** In this theta case suppose each \(b_i\ge2\).
If no Seifert circle is trivalent in four or more of the
blocks, then
\[
                        |V_K(-1)|\ge (g+1)^2 .                  \tag{3}
\]
This bound is attained in every positive even genus, including
with \(E=0\) and \([t]V_K=0\). Thus the determinant can be
essential even after (1) and (2) give no obstruction.
With [four blocks on one circle](jones-theta-gap.md) there
are examples of determinant one with an arbitrarily long
initial Jones gap, all at diagram genus fourteen.

## Leading order

For clarity, group each negative class to one variable of
weight \(X^{-b_i}\), keeping every positive crossing as a
separate variable of weight \(X\), where \(X=-t\). Work
in the contracted graph with the binary form \(\Omega\)
transported from the original diagram. Within each block,
the form vanishes by the [planar disk argument](jones-genus-two-blocks.md#the-attachment-and-the-projection).
Cycles in different blocks are disjoint or meet at just one
Seifert circle. Their pairing is then given by alternation
on that disk.

For a set \(T\) of included edges in the independent-weight
expansion, let \(W_T\) be its cycle space, \(m(T)\) the sum
of its exponents and \(f(T)\) half the restricted rank of
\(\Omega\). The [coefficient calculation](jones-signed-flats.md#coefficients-in-label-variables)
gives order at least
\[
              g+\sum_i \big(m(T_i)-\dim W_{T_i}\big)+f(T)        \tag{4}
\]
where \(T_i\) is the part in block \(i\). Indeed the cycle
spaces form a direct sum over blocks. Terms with bridges
vanish. When \(f(T)=0\) and there are no bridges, (4) is exact
and the leading coefficient is \((-1)^{m(T)}\).

Inside a block, avoiding the negative label gives minimum zero
for \(m(T_i)-\dim W_{T_i}\), only at the empty set. Including
it gives minimum \(k_i-b_i-1\), attained on shortest paths
with arbitrary nonempty selections at the parallel steps.
These assertions follow from the
[incidence rank computation](jones-one-negative-class.md#the-first-order),
without requiring that the block itself bounds a knot surface.
The latter number is odd, so there is no tie between the two
options. The lower value comes from including the negative
label exactly in the active blocks.

At this minimum the entire selected space is isotropic by
compatibility, since its generators are shortest cycles.
The alternating sum over the nonempty choices on each
parallel step gives one, so each shortest vertex path
contributes one. This proves (1).

## The bound for the next coefficient

Let \(n\) be the number of active blocks and let \(d\) count
those with \(b_i=k_i\). Under the additional uniqueness
hypotheses, the minimum comes from just one set of edges.
The corresponding space \(W\) has basis \(x_1,\ldots,x_n\)
of the active shortest cycles. On this space there are
exactly \(n\) distinct nonzero edge restrictions. Thus by
the [first two coefficients](jones-signed-flats.md#coefficients-in-label-variables)
the minimum term contributes \(n-2g\) at order \(E+1\).

Any other contribution there must increase the sum of local
costs in (4) by just one, and keep \(f(T)=0\). Only a single
block can change. Here are all the possibilities.

1. Delete an active shortest cycle, leaving its block empty.
   This costs one only when \(b_i=k_i\), giving \(d\)
   contributions of one.
2. Add the shortest cycle in an inactive block with
   \(k_i=b_i+2\). Its path is unique even in the multigraph.
   It contributes one if orthogonal to \(W\).
3. Add a subset of at least two edges of one positive parallel
   bundle. For an empty block this is exactly positive rank one.
   In an active block still using the negative label, it is the
   [rank increase of one](jones-one-negative-class.md#computing-the-next-order)
   from the unique shortest edge path. The path itself has no
   parallel choices. All such extra bundles are disjoint from
   the chosen edges.

For the third possibility let \(U_B\) be the even subsets of
bundle \(B\), regarded as cycles. Partition the edges of \(B\)
by the equivalence relation that the pair of two edges is
orthogonal to \(W\). This is an equivalence since orthogonality
is linear. A selection of size at least two contributes if
and only if it lies in one class, since all its pairs span
its cycle space. On a class of size \(j\) the sum of the
signs is \(j-1\). This is the dimension of its even subspace.

The useful extra restriction is that **all the directions
counted in 2 and 3 lie in \(W^{\perp_J}\)** for the nonsingular
knot intersection form \(J\). Their supports are disjoint
from the chosen cycles, so the diagonal correction
\(J-\Omega\) vanishes on these pairings. The same holds
between different \(x_i\), and \(J\) is alternating. Thus
\(W\subseteq W^{\perp_J}\). The counted directions are
independent modulo \(W\). The even subspaces use disjoint
sets of edges, and a new shortest cycle in 2 is the only
one of these directions reading its negative label. Therefore
their total dimension is at most
\[
                    \dim W^{\perp_J}/W=2g-2n .
\]
This gives \(n-2g+d+(2g-2n)=d-n\) as an upper bound and
proves (2). The nonsingularity of \(\Omega\) was not needed.

For Jones one we now need \(d=n\), hence \(g=n\) by (1).
Each active block has positive return length \(k_i=b_i\).
Its cycle rank is at least two, since in rank one every
edge of that cycle would have the same label, contradicting
the sign erasures. The sum of the ranks is \(2g=2n\), so
these are all the cyclic blocks and each has rank two.
Suppressing degree-two vertices of a nonseparable block
of rank two gives two vertices of degree three with three
edges between them. Indeed the total degree excess above
two is two, and a single vertex of degree four would give
two cycles meeting at a separating vertex. The label
classes are now precisely the three paths. Uniqueness
and parity give the asserted lengths.


## The determinant on the theta blocks

Let \(y_i\) use the negative and longer positive paths in
block \(i\), so \(x_i\) uses the negative and shorter ones.
Choose as coordinate labels the shorter and longer positive
paths in each block. Then \(x_i,y_i\) are the corresponding
dual coordinates. The negative label in block \(i\) reads
their sum modulo two.

Apply the [integral lift](jones-checkerboard-lift.md) in
this basis, ordered with all \(x\)'s first. Compatibility
gives zero in the upper left block of the lifted form \(Q\).
In the signed update the shorter positive contribution to
this block cancels the negative one. Thus the full matrix is
\[
      M=\begin{pmatrix}0&C\\ C^t&Z\end{pmatrix},
      \qquad |V_K(-1)|=\det(C)^2 ,
\]
where \(|C_{ii}|=b_i\) and for \(i\ne j\) the entry is
zero or a signed unit according as \(\Omega(x_i,y_j)\)
is zero or one. Indeed each negative column has just the
two nonzero coordinates of its block, both signed units.

Draw an arrow \(i\to j\) for a nonzero off-diagonal entry
of \(C\). In expanding \(\det C\), only arrows belonging to
directed cycles matter. Three observations constrain these
cycles.

* Any simple directed cycle uses a single shared Seifert
  circle. In the block-cut tree all its block vertices have
  a common adjacent cut vertex. Indeed a cycle passing through
  two different cut vertices would have to pass twice through
  an intermediate block to return. Equivalently, if the two
  neighbors of a block in the cycle met it at different
  vertices, the rest of the cycle would connect those vertices
  off that block, contradicting maximality of the block.
* Every participating block is trivalent at that circle.
  The two cycles \(x_i,y_i\) must both visit it for an outgoing
  and an incoming arrow. At a degree-two visit they would use
  the same sites. Then an incoming arrow would contradict
  compatibility of the shortest cycles. Also the blocks
  alternate sides of the common circle along a directed cycle.
  Alternation of ends cannot occur for blocks on the same
  side, since each joins its sites within that side without
  meeting the other. Thus a cycle longer than two needs at
  least four trivalent blocks at one circle.
* At a fixed circle a block has at most one partner with
  arrows in both directions. Here are details. Write \(A_i\)
  for the two sites of \(x_i\) and \(c_i\) for the third site
  of block \(i\). For a partner \(j\), the pair \(A_j\) is
  in one of the gaps of \(A_i\), and \(c_j\) is in the other,
  since \(y_j\) alternates with \(x_i\). Likewise \(c_i\) lies
  in the interval \(I_j\) between the two sites of \(A_j\)
  avoiding \(A_i\). If a second partner \(k\) existed, \(I_j\)
  and \(I_k\) would both contain \(c_i\). The two partners
  are on the same side of the circle and cannot alternate.
  Thus their intervals are nested, say \(I_k\subset I_j\).
  But \(c_k\) is outside \(I_j\), in the other gap of \(A_i\).
  Joining a site of \(A_k\) to \(c_k\) would then alternate
  with \(A_j\), a contradiction.

Under the hypothesis of Theorem 3, only cycles of length
two remain. Their undirected edges form disjoint paths,
including isolated vertices. In fact each theta block has
only two trivalent vertices, with at most one partner at
each. An undirected cycle of these edges would have to
use a single common circle, already excluded by the partner
bound.

Discard the entries that cannot contribute to the determinant
and order these paths consecutively. On a path the determinant
of the first \(j\) vertices satisfies
\[
 D_0=1,\quad D_1=C_{11},\quad
 D_j=C_{jj}D_{j-1}-C_{j-1,j}C_{j,j-1}D_{j-2} .
\]
Since \(|C_{jj}|\ge2\), the absolute values increase by at
least one at each step. A path on \(r\) vertices contributes
at least \(r+1\). Multiplying over all paths proves (3).
The proof in fact only requires absence of directed cycles
of length at least four.

## Equality in every positive even genus

For even \(g>0\), chain \(g\) theta blocks. In each block
use paths \(N,P,L\) of signed lengths \(-2,2,4\), respectively.
The ending trivalent circle of each block is the starting
circle of the next. At such a circle use the oriented order
\[
                  P_i,\ L_{i+1},\ N_i,\ N_{i+1},\ L_i,\ P_{i+1}.
\]
Thus each block starts in cyclic order \(N,P,L\) and ends
in the reverse cyclic order. Use these orders at the two
free ends too. For a realization, nest the successive
trivalent circles. In the annulus between two successive
ones put three disjoint chains of disks and crossing bands.
Orient the trivalent circles alternately, and the degree-two
circles so the adjacent arcs at the crossings are coherently
parallel. The paths have even length, giving precisely the
reverse order at the other end. The prescribed interleaving
is possible since the two blocks arrive from opposite sides.

The \(x\)'s are compatible. Between adjacent blocks the
three pairings \(x_i,y_{i+1}\), \(y_i,x_{i+1}\) and
\(y_i,y_{i+1}\) all equal one. The mod-two intersection form
is \(\Omega\), as every path length is even. Its upper right
block is the adjacency matrix of the path on \(g\) vertices,
invertible in even order by the tridiagonal recurrence.
The surface has just one boundary component since the
radical dimension is the boundary count minus one. This
checks knothood.

In the [auxiliary signing graph](jones-checkerboard-lift.md#construction-from-the-crossing-word)
the negative column in block \(i\) joins \(x_i,y_i\).
Together with \(y_{i+1}\) this makes a four-cycle. Its sign
product is positive by total unimodularity. There is a
second such four-cycle with the roles reversed. Multiplying
the two sign relations, the common \(y_i,y_{i+1}\) edge
disappears. This says that
\(C_{i,i+1}C_{i+1,i}\) has the sign of \(C_{ii}C_{i+1,i+1}\).
Multiply rows by signs to make each diagonal entry two.
Now each adjacent off-diagonal product is one, so
\(D_j=2D_{j-1}-D_{j-2}=j+1\). This proves sharpness.
All cycles are active and balanced, with no possible
additions in 2 or 3 of the coefficient proof. Hence
\([t^0]V_K=1\) and \([t]V_K=0\).

## Checks

The [checker](../scripts/jones-negative-blocks.py) finds blocks
from the fundamental dependencies of the crossing labels.
The matroid of labels is dual to the cycle matroid, with
the same direct sum components. Equivalently, decomposing
the columns into complementary spans splits the binary cycle
space on those edge sets, and conversely. A shortest path
uses only edges that increase the distance from its start by
one and still allow the required remaining distance. Thus
all possible turns at a vertex away from the negative edges
are obtained by taking one such incoming and one outgoing
edge. At a vertex on the contracted forest the negative
sites are fixed, and any incident shortest choice completes
the turn if needed. The checker returns an inconclusive
result if these hypotheses are unavailable.

~~~sh
python3 -S scripts/jones-negative-blocks.py --self-test
python3 -S scripts/jones-negative-blocks.py 3 -1 2 -1 2 2 2 2 2
~~~

The tests compare small examples with the binary state sum
and check the sharpness construction by the integral lift
in genera two, four, six and eight. The
[Lean module](../Proofs/JonesNegativeBlocks.lean) checks the
order and dimension inequalities and the path determinant
recurrence. The topological decomposition, the coefficient
argument and construction of the integral matrix are on paper.
