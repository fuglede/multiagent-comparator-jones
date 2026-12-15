# A spanning tree formula for cycles of odd components

Take a connected simple planar graph \(P\) with nonzero
integer edge rates. Let \(T\) describe adjacency of the
components of the odd-rate subgraph as in the
[tree theorem](jones-odd-tree.md), including isolated
vertices in that subgraph. Suppose the following hold.

* \(T\) is a cactus. Each edge belongs to at most one simple
  cycle. Different cycles may meet at vertices.
* Across each edge on a cycle the matrix of rates has exactly
  four nonzero entries, forming a square
  \(\left(\begin{smallmatrix}x&-x\\-x&x\end{smallmatrix}\right)\).
* For a bridge of \(T\) use the [costs and hypothesis of the
  tree theorem](jones-odd-tree.md). A nonzero total costs one,
  zero total with a nonzero margin costs two, and two vanishing
  margins cost four. In the middle case each vector of row
  or column sums must have support of size at most two.

**Theorem (paper).** The order of the all-terminal reliability
polynomial at \(y=-1\) is exactly
\[
           D=\sum_{e\ {\rm bridge\ of}\ T} d_e
                         +4\sum_{\gamma}(|\gamma|-1),           \tag{1}
\]
where \(\gamma\) runs through the simple cycles of \(T\).
In particular, there are no constant Jones lines moving a
spanning set of distinct binary labels with this graph of
rates, by the [reliability reduction](jones-reliability.md#the-graph-of-active-labels).
One may divide rates by their gcd before testing the graph.

There is a formula for the first nonzero coefficient. Put
\(y=-e^{-h}\) and write \(C_P\) for the connected spanning
sum after division by \(y^{\sum a_e}\). For a spanning tree
\(\tau\) of \(T\) keep all edges within the original odd
components and just the interactions in \(\tau\), giving
\(P_\tau\). Then
\[
                   C_P =\sum_\tau C_{P_\tau} + O(h^{D+1}).      \tag{2}
\]
Normalize each summand by its own total rate. In fact deleting
squares leaves this total unchanged. The [tree formula](jones-odd-tree.md#combining-all-three-costs)
gives order \(D\) for every summand, with the same sign,
since the edges of cost one or two are present in every tree.
Thus (2) suffices for the theorem.

For example, take any number of triangles joined at single
vertices in a cactus. Each vertex of this cactus can be
replaced by an odd tree with one edge for each incident
interaction. Use fresh endpoints for the outer ends of
these edges and a common center at each vertex. Replace
each adjacency by a square on its two designated odd edges.
The graph is planar by drawing a tetrahedron along each
original edge with its two centers as terminals. Every
triangle adds eight to the order.

## Graphs of parts

Use the [partition expansion](jones-odd-tree.md#cutting-a-tree-edge).
For fixed partitions of the odd components, the vertices
now come in sets, one per node of \(T\). Count only the
edges between sets, with weights \(e^{h m}-1\) for their
aggregate rates. Keep a connected auxiliary graph within
each set for planarity, with none of its edges counted in
the sum \(K\). Identifying vertices of one set combines
parallel rates by addition. A square survives unchanged or
disappears if its two vertices at either end are identified.

We prove for these graphs of parts the bound and identity
\[
          K=O(h^D),\qquad K=\sum_\tau K_\tau+O(h^{D+1}).         \tag{3}
\]
Here \(K_\tau\) just deletes interactions outside \(\tau\).
A bridge retains its original cost under identifications,
even if the resulting matrix would qualify for a higher
one. The lower bound of the tree theorem uses only the
vanishing conditions at the assigned cost, so every
\(K_\tau\) is \(O(h^D)\). A missing interaction on a cycle
allows us to delete that edge of \(T\) and apply (3) on
the smaller cactus, since all trees using it give zero.
The other edges of that cycle become bridges of cost four.
A missing bridge makes both sides zero.

Summing (3) with the internal factors gives (2). The planar
hypothesis for (3) holds for each term that matters because
a part disconnected in the underlying graph has zero internal
factor identically. We first prove two facts about (3).

## One cycle of squares

For a single cycle of length \(r\), assume all squares
survive. A vertex in a node's set unused by either neighboring
square is isolated and can be discarded along with the entire
term. Thus each set consists of two, three or four vertices,
according as the two incident pairs coincide, meet once
or are disjoint.

**No two consecutive sets have size two.** Otherwise the
four vertices at these sets carry a tetrahedron, using
the two auxiliary connections. The remaining sets form a
connected graph when auxiliary edges are included. They
meet all four vertices by the two neighboring squares.
Contracting them gives a \(K_5\) minor, impossible in the
plane. This argument also applies if there are extra unused
vertices serving in auxiliary paths at the two sets.

The rest of the single-cycle calculation needs only this
prohibition, so it remains valid after any changes that
preserve it, even without a new planar drawing. Deleting a
square isolates a vertex at its end of size at least three,
so each tree term is zero. We claim \(K=O(h^{4r-3})\),
one order above (1).

At a set of size four the two squares have no common
vertex. Two such breaks disconnect the graph. One break
opens the cycle into a path. At a set of size three the
neighboring squares meet at just one terminal vertex. At a
set of size two they continue through a common pair.
Thus we have links consisting of one square or of two
successive squares through a common pair. Consecutive links
meet at one terminal. The links form a path if there was
a break, and a cycle otherwise. In the cyclic case there
are at least two links, possibly just two sharing both
terminals.

For a link of length \(s=1,2\) let \(C\) be its connected
sum. In the cyclic case also let \(F\) count choices with
two connected components separating its terminals.
Then
\[
                       C=O(h^{4s}),\qquad F=O(h^{4s-3}).
\]
The first bound is the tree estimate for the path of \(s\)
squares on pairs. For one square, two components on four
vertices need at least two edges. For two squares on six
vertices, four edges would have to form a spanning forest
with the two specified roots in separate trees. Its sum
of products of rates vanishes. Indeed this sum is the
determinant of the weighted Laplacian with those two rows
and columns removed. This follows by Cauchy–Binet on the
incidence matrix, since the nonzero minors are exactly the
rooted forests with signs of modulus one. The indicators of
the three sets of two vertices are in the kernel by the
zero margins. Hence that four-row minor is zero.

In the path case all links must be connected. In the cyclic
case at most one can separate its terminals. Every component
of a link must meet a terminal unless it is the entire graph.
Consequently the possible products have total order at
least \(4r-3\), as claimed. This proves (3) on one cycle.

## Keeping track of an interface

For a graph with a set \(S\) of terminals in a single node,
let \(Z_\pi\) be its spanning sum for choices in which each
component meets \(S\) and the induced terminal partition is
exactly \(\pi\). For any partition \(\rho\) of \(S\) let
\(Z/\rho\) denote the connected sum after identification
within its blocks. Then
\[
             Z/\rho=\sum_\pi [\rho\vee\pi=\mathbf1]Z_\pi,       \tag{4}
\]
where the join is generated by both equivalence relations
and \(\mathbf1\) is the one-block partition.

The matrix is invertible over the rationals. It factors
as the refinement matrix times a diagonal matrix times
the transpose of the refinement matrix. The diagonal entry
at \(\sigma\) is
\((-1)^{|\sigma|-1}(|\sigma|-1)!\). Indeed the sum of those
entries over coarsenings of a partition with \(k\) blocks
is the linear coefficient of \(z^k\), by sorting colorings
by equal colors. Thus it is one for \(k=1\) and zero for
larger \(k\).

It follows that if (3) holds for **every** identification
of the interface, it holds entry by entry for its spanning
sums \(Z_\pi\), including the order bound. For at most
three terminals it is enough to have a connected exterior
graph adjacent to all terminals in a planar drawing. Every
nontrivial identification then needs only one block of
size greater than one. Contract a tree through this exterior
joining the desired terminals and delete all other exterior
edges. In particular we need no planar realization of
crossing pairings of four terminals.

## Removing an end cycle

Induct on the number of edges of \(T\), with trees covered
by the tree bound. First handle missing matrices as above.
A leaf node joined by a bridge can also be removed. Use
the open sums of that single edge at its parent node,
as in [the rooted tree argument](jones-odd-tree.md#cutting-a-tree-edge).
Each costs at least the bridge cost. For each realized
parent partition identify its blocks in the rest of the
graph. This preserves planarity by contracting paths in the
chosen subgraph of the removed branch. Apply induction to
the remainder and multiply. Every tree includes the bridge,
so this proves (3) in that case.

Otherwise a cactus with more than one cycle has an end
cycle meeting the rest at a single node \(A\). This follows
by taking an end block of the block-cut tree, since there
are no leaves. Use \(G\) for the graph on this cycle and
\(H\) for the remainder. At \(A\), let \(S_1,S_2\) be
the two attachment pairs of the cycle and \(S=S_1\cup S_2\).
Include just \(S\) of the vertices of \(A\) in \(G\), and
all of \(A\) in \(H\), so their intersection is \(S\).
With auxiliary edges allowed, \(H\) is connected. Other
cycle nodes have no unused vertices in any nonzero term.

We use two alternatives in \(H\) with the auxiliary edges
allowed. In the first, open the cycle at \(S\). In the
second, open two pieces of the remainder instead. This
distinction is needed because an arbitrary identification
of four terminals could destroy planarity.

### Two vertex-disjoint paths

Suppose \(H\) contains two vertex-disjoint paths from
\(S_1\) to \(S_2\), with a common endpoint of the sets
allowed as a path of length zero. Contract the paths and
discard the rest of \(H\), retaining auxiliary connectivity
at \(A\). This makes \(A\) a two-vertex set on the cycle
with both pairs coincident. More explicitly, contracting
the paths leaves two distinct terminals, connected by
the image of the auxiliary graph of \(A\). Contract that
connection down to one auxiliary edge. The cycle edges
outside \(A\) are untouched. By the planar prohibition in
the single-cycle proof neither neighbor of \(A\) can be
a two-vertex set. No other consecutive pair of such sets
is possible either.

Therefore (3) holds on \(G\) under **every** identification
of \(S\). If a square disappears we have the missing-edge
case. Otherwise no consecutive two-vertex sets can arise
even when the identification is nonplanar. By (4) we obtain
(3) for all open sums \(G_\pi\) at \(S\).

The connected sum of the whole graph is
\(\sum_\pi G_\pi (H/\pi)\). For each realized partition
the identifications in \(H\) preserve planarity, using the
actual chosen components of \(G\) as contraction paths.
The same is true of a partition realized by a tree term of
\(G\), since that choice is also allowed in \(G\).
Apply induction to \(H/\pi\). Multiplying the expansions
gives (3), because the orders add and the spanning trees
are precisely all pairs of trees on the two cacti.

### A separating vertex

If the paths do not exist, the vertex form of Menger's
theorem gives a vertex \(z\) whose removal separates
\(S_1\) from \(S_2\), allowing removal of a terminal itself.
The separating set is nonempty since \(H\) is connected.
The vertex \(z\) belongs to \(A\) by auxiliary connectivity
inside \(A\).

Separate \(H\) at \(z\) into \(H_1,H_2\), meeting just
there, with \(S_i\subset H_i\). Assign components of
\(H-z\) avoiding both pairs to either side. Each node other
than \(A\) stays on one side by its connected auxiliary
graph. Each branch off \(A\) stays together since its
matrices are nonzero. The auxiliary graph of \(A\) on
each side remains connected to \(z\) by taking paths to
\(z\) in the original auxiliary graph. Thus both pieces
are smaller cacti, allowing the lone node. No interaction
is split between the two pieces. In particular every
nonzero entry of a matrix out of \(A\) to a particular
neighbor stays on that neighbor's side.

Open \(H_i\) at \(S_i\cup\{z\}\), of size at most three.
The rest of the cycle off \(A\), with its auxiliary edges,
is a connected exterior adjacent to \(S_i\) and to the
opposite pair. If necessary extend it to reach \(z\)
through the opposite side along an auxiliary path ending
at \(z\). This gives exterior access to all these terminals
without meeting the interior of \(H_i\). Thus every terminal
identification is planar. Induction and (4) give (3) for
all open sums of each \(H_i\).

For each pair of open choices join their blocks at \(z\).
If the resulting block containing \(z\) misses \(S\), the
choice cannot contribute to connectivity. Otherwise each
block meets \(S\), inducing a partition \(\rho\) there.
Multiply the two open sums by the connected sum \(G/\rho\).
These are the complete terms, by conditioning on the
chosen edges of the two pieces. For realized choices, also
including choices in their tree terms, the contraction in
\(G\) is planar. Use the actual chosen components of \(H\)
and keep the image of the auxiliary graph of \(A\) for
connectivity there. Apply the single-cycle calculation,
including the missing-edge case, to \(G/\rho\).
Again the orders add and the spanning trees are precisely
the independent choices of spanning trees of the pieces.
This finishes the induction and proves (2).

The proof uses the square hypothesis to control contacts
at the ends of a cycle. It does not cover general balanced
matrices on cycles or overlapping cycles sharing an edge.
As with the tree theorem, the conclusion concerns a fixed
polynomial on an infinite twist family. The individual
unknot question remains open.

## Independent checks

The [edge calculation](../scripts/jones-odd-cactus.py) computes
the connected sum in a Laurent variable before taking any
derivatives. It checks (2) on two triangles with coincident
attachment pairs, two with a separating vertex, the latter
with an additional bridge, and a four-cycle with two links
of length two. The orders are respectively 16, 16, 18 and
12. These examples test the formula. The general proof
and its topological application are on paper.
Under a different [two-terminal hypothesis](jones-odd-networks.md)
one can allow arbitrary overlaps between cycles.

~~~sh
python3 -S scripts/jones-odd-cactus.py
~~~
