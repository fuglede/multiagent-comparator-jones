# Jones detection with forests in the neighborhoods of pairs

**Theorem (paper).** Suppose every negative crossing of
a classical knot diagram interlaces exactly two crossings,
both positive. Form \(G\) on the distinct pairs that
occur as these neighborhoods, joining two pairs when
their members interlace. Suppose that **for each vertex
of \(G\), its neighbors induce a forest**. Then the
Jones polynomial detects the unknot in this class.

Equivalently \(G\) contains no wheel as a subgraph.
Here the rim can be any cycle, including a triangle,
and extra edges on the rim are allowed. The test is on
the original diagram. There is no condition on the
other positives or on connectivity.

In fact a remaining counterexample in this sign class
would need a **\(K_4\) or an induced wheel with four
rim vertices** in \(G\). Choose one crossing of each
pair to represent \(G\) by chords. The two endpoints
of a hub divide the circle into two intervals. Every
neighbor has one end on each, and adjacency in the
neighborhood means the two orders agree. On a shortest
cycle there take the first vertex \(x\) in the first
order, with its cycle neighbors \(u,v\) in that order.
If the length is at least four, all the other cycle
vertices precede \(x\) in the second order, and
\(x\) precedes \(u,v\) there. The other cycle neighbor
of \(u\) therefore precedes \(u\) in the first order.
It also precedes \(v\) in both orders, so is adjacent
to \(v\). Shortest length now forces a square.
The [wheel block argument](jones-wheel-blocks.md)
handles many of the remaining graphs with such a square.

The theorem includes both the [partial 2-tree theorem](jones-partial-two-trees.md)
and the [edge-disjoint triangle theorem](jones-pair-twins.md).
A wheel contracts to a \(K_4\) minor, and a cycle in
a neighborhood requires triangles sharing edges.
Below are classical examples with shared edges and a
\(K_4\) minor to which the new theorem applies.

**Sharp coefficient corollary.** For connected
interlacement with one through fourteen triangles in
\(G\), some coefficient through degree five of
\(V(e^h)-1\) is nonzero. The
[fifteen-triangle example](jones-triangle-tree.md#fifteen-triangles-suffice-for-cancellation)
first differs from one in degree six.

The extra difficulty is that even with just one
independent cycle beyond the triangles, there can
be many induced squares and pentagons. We express
the excess rank as a sum of two cycle ranks. This
reduces the problem to counting short induced paths
in a chain of triangles, with a Fibonacci bound.

## Two incidence graphs

Take a connected graph with \(n\) vertices, \(m\)
edges and \(t\) triangles satisfying the neighborhood
hypothesis. Put \(\rho=m-n+1\). Every set of triangles
is independent in the binary cycle space. Indeed a
nonempty vanishing sum gives at any participating
vertex a nonempty even subgraph of its neighborhood,
impossible in a forest. Thus \(\rho\ge t\), also
componentwise in disconnected graphs.

Here is a more precise identity. Form the bipartite
incidence graph \(B\) of edges and triangles, with
\(p\) connected components called pieces. An edge in
no triangle is a piece by itself. At a vertex \(v\)
write \(c_v\) for the number of components on its
neighbors, counting isolated neighbors. Each such
component belongs to a single piece, since an edge
between two neighbors makes a triangle with \(v\).
Form a bipartite multigraph \(A\) on the vertices
and pieces, using one incidence for **each** of
these components. Parallel incidences are allowed.
The graph \(A\) is connected by connectivity of the
original graph. Its cycle rank and that of \(B\)
satisfy
\[
 \begin{split}
 \rho(A)&=\sum_v c_v-n-p+1=2m-3t-n-p+1,\\
 \rho(B)&=3t-m-t+p,\\
 \rho(A)+\rho(B)&=\rho-t.                                      \tag{1}
 \end{split}
\]
Indeed \(c_v\) is the degree of \(v\) minus the
number of triangles through it.

Split each vertex \(v\) into copies, one per incidence
in \(A\), assigning the edges accordingly. All triangles
survive. Within each piece, the edge and triangle nodes
containing a fixed copy form a connected subtree of
\(B\), the subdivision of that component of the
neighborhood. Gluing the copies back at their original
vertices recovers the graph.

* A tree component of \(B\) gives a 2-tree on the
  split vertices. Start at an edge node and add the
  triangles in order away from it. Each new triangle
  introduces a new vertex on its parent edge. Indeed
  its third vertex cannot already occur on the other
  side of that edge node, by the connected subtree
  property. The two new edge nodes are its children.
* The same argument applies to branches off a cycle
  in a unicyclic component of \(B\). Begin with all
  triangles of the cycle and their edges. The remaining
  triangles can be added along edges one at a time,
  each introducing a new vertex.

When \(\rho=t\), both incidence graphs are forests.
The pieces are then 2-trees glued along single vertices
in a tree, so the blocks are 2-trees, including bridges.
In particular the graph is chordal and has no \(K_4\)
minor. For the latter, a model with four pairwise
adjacent connected vertex sets can be restricted to
a single block by pruning at cut vertices. Only one
set can use a cut vertex, and the other three must be
on the same side. Within each block the
[degree-two elimination test](jones-partial-two-trees.md#graph-facts)
applies.

When \(\rho=t+1\), one of \(A,B\) has a unique cycle,
the other none. We will treat both possibilities.

## Reduction of the diagram

Use the [reduction to the color calculation](jones-partial-two-trees.md#reduction-to-the-color-calculation)
on each connected interlacement summand. We may assume
that the summand has two triangles sharing an edge in
\(G\), by the earlier edge-disjoint theorem. Write
\(c_j=[h^j]V(e^h)\) and assume \(c_2=c_3=0\).

Here are the details that permit the use of that
reduction with the new hypothesis.

1. The count of excess rank, outside variation, joins
   and exceptional vertex values uses only \(\rho\ge t\).
   Twin promotions add isolated vertices or leaves.
   The small components add trees or paths with no new
   triangles, apart from the overlap which can attach
   one new triangle along an edge. None of these
   operations makes a cycle in a neighborhood. Attaching
   a triangle simply adds a leaf in each old endpoint's
   neighborhood and a single edge at the new vertex.
2. If \(\rho=t\) on the original graph, it has no
   \(K_4\) minor by (1), so the entire partial 2-tree
   proof applies. This includes all the complications
   of a redundant join, a large remaining outside
   component, or an overlap. If the rank excess is
   greater than one the two assumed vanishings are
   already impossible.
3. It remains to consider \(\rho=t+1\) on the
   original graph. The count forces all joins between
   components to be tree links. A support containing a
   nonedge then has size two and the two copies become
   a path of length two. All clique supports have size
   at most three. There is no exceptional outside
   component or overlap. Thus the final graph is
   connected with the same \(t\), rank \(t+1\), and
   all its neighborhoods are still forests. There are
   exactly \(t\) marks, the vertices with \(r_i=x_i-1=1\).
   All other \(r_i\) are zero. Edge lengths are zero
   or positive odd integers. There are no additional
   corrections from missing pairs.

We prove \(c_5-6c_4<0\) in this remaining case.

## A bound in terms of short induced cycles

Write \(s_j\) for the number of induced cycles of
length \(j\) in the final graph. Call two triangles
sharing an edge a diamond, and count them by \(q\ge1\).
Let \(f\) count induced fans on five vertices (a path
on four vertices and a hub adjacent to all four).
Let \(b\) count induced copies of \(K_{2,3}\) with
two of the three leaves joined by an edge. Then
\[
 c_5-6c_4\ \le\
  30(2s_4+s_5)-96b-\big(48+6t+30q+18f\big).                    \tag{2}
\]

Indeed the [coefficient calculation](jones-partial-two-trees.md#terms-through-degree-five)
requires no \(K_4\) and at most seven edges on each
five-element set. The latter follows since at a vertex
of degree four in that set, its four neighbors have
at most three edges, and if all degrees are at most
three there are at most seven edges as well.
Use [the incidence estimate](jones-partial-two-trees.md#excluding-rank-t-plus-one)
through (8), using triangle independence proved above.
Its remainder \(R\) is at most
\(60s_4+30s_5-96b-18f\) by the five-vertex table and
the square bound, since all long edge terms in it are
nonpositive.

If \(p_0\) counts marks on vertices of triangles,
the amount subtracted from \(R\) is at least
\(18t+66q\) when \(p_0\le1\), sufficient since
\(q\ge1,\ t\ge2\). For \(p_0\ge2\) it is at least
\(6t+12p_0+30q\). In obtaining this bound the
diamond term was estimated with four marks in its
union. With \(W\) marks we gain \(12(4-W)\) on that
diamond. Even using just one diamond and \(W\le p_0\)
gives (2).

To count fans, any three successive triangles along
a simple path in \(B\), with distinct shared edges,
give a fan. At the intersection of those two edges
the neighbors form a forest, so the three edges there
make an induced path of length three. The three
triangles determine the fan, and conversely each fan
has exactly these three triangles with a unique middle
one. Thus a chain of \(k\ge2\) triangles gives at
least \(k-1\) diamonds and \(k-2\) fans. Its contribution
to \(6t+30q+18f\) is at least
\[
                         54k-66 .                               \tag{3}
\]
On a cyclic chain of length \(k\ge4\) we get at
least \(54k\), using all \(k\) diamonds and fans.

## Paths in a chain of triangles

Consider two vertices \(x,y\) of a 2-tree. Write
\(P_i(x,y)\) for the number of induced paths of
length \(i\) between them. Include the empty path
for \(x=y\). If their distance is at least \(d\), then
\[
             2P_d+P_{d+1}\le 2F_{d+1},                          \tag{4}
\]
where \(F_1=F_2=1\) and \(F_{j+2}=F_{j+1}+F_j\).
In particular for \(d=2,3,4,5\) the bounds are
\(4,6,10,16\).

To prove this, the cases \(d=0,1\) are immediate.
For \(d=1\) with nonadjacent terminals there are at
most two common neighbors. They must be adjacent
by chordality, and three would give a \(K_4\).
For \(d\ge2\) work on the unique shortest route in
the edge-triangle incidence tree between the two
subtrees of nodes containing the respective terminals.
This is a chain of triangles with \(x,y\) the
unshared tips of the first and last triangles.
Indeed a first shared edge containing \(x\) would
give a closer start, and the same holds at the end.
The route includes all three edges of each of its
triangles when viewed as a graph on the original
vertices. An induced path between the terminals
stays in this chain. An excursion into a branch off
it would return through the same edge, whose endpoints
are adjacent. This also follows by removing the
extra degree-two vertices in reverse construction order.

At the end of the chain the last two triangles
can be written \(u v y,\ u v w\), with \(v\) the
tip newly added at the penultimate step on \(u w\).
For a chain of just two triangles take \(w=x\).
Within the chain \(v\) has neighbors \(u,w,y\).
An induced path to \(y\) therefore ends either
through \(u\) or through \(w,v\), since \(u y\)
would be a chord in a path ending through \(u,v\).
The distances from \(x\) to \(u,w\) are at least
\(d-1,d-2\), respectively. Apply (4) at these two
smaller indices to the prefixes and add. This proves
the Fibonacci bound.

If the distance is \(d\ge2\) the chain has at least
\(2d-2\) triangles. Indeed for \(k\) triangles
group the \(k-1\) successive shared edges into
consecutive pairs. Use their common vertex for
each pair and an arbitrary endpoint for an unpaired
last edge. Consecutive choices belong to a common
triangle, giving distance at most
\(1+\lceil(k-1)/2\rceil\).

We will also use a refinement for distance two.
There are either two length-two paths and no induced
length-three path, or one length-two path and at most
one induced length-three path. In the first case
use (4). In the second case the common neighbor
must see both internal vertices of any induced
length-three path by chordality. Its neighborhood
is a forest, with a unique path between the terminals.
In particular if both lengths occur we have at least
three triangles along the chain, since a two-triangle
chain gives two common neighbors.

## A cycle among the pieces

Suppose \(\rho(A)=1\). Split one incidence on its
unique cycle, giving that piece's copy of the vertex
a fresh name. The resulting graph is a tree of
2-tree blocks, and recovering the original graph
identifies two vertices \(x,y\). Their distance is
at least four. A shorter path would give a loop,
parallel edges, or a triangle failing to lift. Each
original edge has a unique copy and every triangle
lifts by construction.

Every induced cycle of length at least four lifts
to an induced \(x,y\) path. Otherwise it would still
be an induced cycle in the chordal graph. The route
from \(x\) to \(y\) through the blocks is fixed.
Thus we can multiply the path counts within successive
blocks to bound the number of cycles. A block traversed
between adjacent vertices contributes only the edge.
In the following list omit such blocks and record
the other within-block distances in decreasing order.
The distance sum **including** the omitted blocks is
at least four. If it exceeds five, (2) is already strict.

* **No distance at least two.** There is only one
  possible cycle. Use \(48+6t+30q\ge90>60\).
* **One distance \(d\ge3\).** At \(d=3,4\), (4)
  bounds \(2s_4+s_5\) by 6 and 10 respectively.
  This also holds if the total distance is five
  since only shortest paths can then count.
  There are at least four or six triangles on the
  chain, so (3) plus 48 gives at least 198 or 306,
  exceeding 180 or 300. For \(d=5\) there are at
  most eight pentagons and at least eight triangles,
  giving \(240<414\).
* **One distance two.** A chain of at least three
  triangles gives \(48+54\cdot3-66=144\), enough
  against \(4\cdot30\) by (4). A two-triangle chain
  gives at most two pentagons if the total distance
  is five. At total distance four it supplies the
  two paths across a diamond, with a third path of
  length two from the other two edges of the cycle.
  Thus \(b\ge1\) and \(120-96<90\).
* **Distances three and two.** Only pentagons can
  count and there are at most \(3\cdot2=6\). The
  two chain bounds plus 48 give at least
  \(150+42+48=240\).
* **Two distances two.** The two chains contribute
  at least \(42+42\), hence the available bound is
  at least 132. At total distance five we have at
  most four pentagons. At total distance four, if
  either chain has just one shortest path the
  refinement after (4) gives \(2s_4+s_5\le6\).
  When both have just one, the bound is four.
  When one has two shortest paths we have \(b\ge1\),
  so \(180-96<132\). Finally if both have two,
  there are four common neighbors of the junctions
  and two disjoint edges on those neighbors. Thus
  \(b\ge4\), more than enough for four squares.

For the counts of \(b\) above, choose the split at
one of the junctions of the relevant paths. Its two
copies both have distance two to the other junction,
so the junctions are nonadjacent in the original
graph. The common neighbors induce a matching with
possible isolated vertices. Indeed a path of length
two there would make a square in the neighborhood
of its middle vertex, using the junctions. Thus
three common neighbors including two joined ones
give exactly the graph counted by \(b\).

This proves strict negativity in (2) when the
extra cycle is in \(A\).

## A cyclic strip of triangles

Now let \(B\) have a unique cycle and \(A\) be a tree.
Only the cycle of \(B\) matters for induced cycles
of length at least four. Other pieces attach at cut
vertices, and triangles added along edges cannot create
new induced cycles of such lengths. Write \(k\) for
the number of triangles on the cycle of \(B\), and
take the **strip** consisting of these triangles and
their edges. Consecutive triangles share an edge,
and the shared edges are all distinct. Since the
other triangles in the piece are added one vertex
at a time, the strip is induced and all its triangles
are the listed ones.

Every vertex of the strip occurs on a single proper
interval of consecutive triangles around the cycle.
In fact the subtree of \(B\) for that vertex meets
the cycle in a connected path if it meets it at all,
since the branches attach at single nodes. If it
occurred in every triangle it would also occur in
every shared edge, contradicting acyclicity of that
subtree. Each triangle is the union of its incoming
and outgoing edges, so each interval has length
at least two in triangle count. A single interval
starts at each triangle, and the sum of the \(k\)
interval lengths is \(3k\).

Here are details on lifting induced cycles in this
strip. Place the triangle indices on a circle, and
represent each vertex by the closed arc from its
first through its last triangle. Adjacency is exactly
intersection. An intersection of two arcs is connected,
since their edge either occurs in one triangle or
is shared between two consecutive triangles. Any
further occurrence would give another cycle in \(B\).

An induced cycle of length at least four must cover
the circle with its arcs. Otherwise cut at an uncovered
point. Intervals on a line cannot give such a cycle,
as the interval ending first has adjacent neighbors.
On the circle the intersections on the cycle are
pairwise disjoint and each arc joins its two such
intersections without meeting other arcs of the cycle.
Thus the intersections occur once around the circle
in cycle order up to reversal. Equivalently, contract
each of these connected intersections to a point.
The remaining parts of the arcs have disjoint interiors
and join consecutive points.

Unroll the triangles onto the line, with a separate
vertex for each translate of an arc. Every finite
segment of consecutive triangles is a chain as in (4),
since passing to the next triangle introduces one new
interval and ends one old one. A hole through a vertex
\(v\) gives an induced path from \(v\) to its next
copy, using the segment from its last triangle to the
first triangle of the next copy, inclusive. Indeed the
first neighbor on this path must extend beyond the end
of the arc of \(v\), and analogously at the other end.
The intermediate arcs lie between these ends. The same
description holds for the part of a hole going forward
between two disjoint arcs.

Consecutive copies of \(v\) have distance at least four.
A path of length one or two would contradict disjointness
of copies or connectedness of a pairwise intersection.
In length three the projected triangle has a common
triangle index. Lifting that index at a chosen copy
lifts all three adjacencies consistently, since each
neighbor has just one translate meeting that copy.
Thus such a path also cannot reach a different copy.
In particular, writing \(d\) for the number of triangles
through \(v\) on the strip, (4) and the chain size bound
give
\[
             k-d+2\ge6,\qquad
             2s_4(v)+s_5(v)\le10 ,                              \tag{5}
\]
where the counts are for induced cycles through \(v\).

If some \(d\ge4\), then \(k\ge8\). Write the triangles
through this \(v\) in order as
\[
                v a_0 a_1,\ v a_1 a_2,\ \ldots,\
                v a_{d-1}a_d .
\]
This is a path in its neighborhood. The vertex \(a_2\)
occurs just on the second and third triangles, since
the shared edges before and after them are \(v a_1\)
and \(v a_3\). A hole avoiding \(v\) must cover the
gap between the second and third indices, so it
uses \(a_2\). Its two neighbors must be \(a_1,a_3\).
These are nonadjacent by the forest condition. The
complementary path lifts from \(a_3\) to the next
\(a_1\) around the strip. Its length for a square
or pentagon is two or three. By (4) with index two,
the remaining contribution to \(2s_4+s_5\) is at
most four. Hence (2) is strict, since
\[
             30(10+4)=420<48+54k .
\]

Otherwise all interval lengths are three, by their
sum. Thus \(k\ge7\) by (5), and the strip is the
square of a cycle of length \(k\). Vertices see the
two preceding and following vertices in cyclic order.
An induced cycle of length four or five has gaps
one or two in this order, with no consecutive ones.
Indeed the arcs cover the circle and three consecutive
starts would make a triangle. Conversely these gap
conditions give an induced cycle.
For \(k=7,8,9,10\) the respective pairs
\((s_4,s_5)\) are
\[
                       (7,0),\ (2,8),\ (0,9),\ (0,2).
\]
For example at \(k=8\) a pentagon has two nonconsecutive
unit gaps. There are five ways to place them among the
five gaps, with eight starts and five ways to root
each pentagon. Larger \(k\) give no short holes.
Thus \(2s_4+s_5\le14\) and again \(420<48+54k\).

This finishes the proof for both incidence graphs.
In particular the new cases with a \(K_4\) minor
and shared edges are already excluded by the first
five coefficients on a connected summand, with no
bound on \(t\).

## Classical examples with a K4 minor

Use the graph \(K_{2,3}\) with one edge between its
three leaves, or \(K_{2,4}\) with a perfect matching
on its four leaves. Each neighborhood is a forest.
Both graphs contain a \(K_4\) minor by using one
matched pair together with the two centers, and
contracting an edge from a center to a third leaf.
Their triangles share edges.

For the first graph use the word
\[
             0\, z\,2\,3\,z\,4\,0\,1\,4\,2\,3\,1 .
\]
For the second use
\[
             0\, z\,2\,3\,z\,w\,4\,5\,w\,0\,1\,4\,5\,2\,3\,1 .
\]
Keep the letters positive. Apply the
[pair replacement](jones-sparse-cycles.md#examples-in-every-order-from-four-on)
to the numbers with internal bits zero and respective
negative multiplicities \((2,2,5,5,2)\) or
\((6,6,3,3,3,3)\), indexed from zero.
For either word one may replace the first \(z\)
by any odd number \(a\) of distinct names, the
second by them in reverse, and increase the lengths
at \(2,3\) by \(a-1\). These are plane words by the
[degree and common neighbor test](jones-sparse-negative.md#sharpness-and-verification).
Give bit zero to the two centers, one to all leaves,
the opposite bit to each negative neighbor of a pair,
and zero to each letter. The odd multiplicities on
the matched edges give exactly the required parities.

At \(a=1\) these diagrams have 27 and 38 crossings.
Their expansions begin respectively with
\[
                   1+54h^4+18h^5,\qquad
                   1+132h^4-36h^5 .
\]
The [checker](../scripts/jones-forest-neighborhoods.py)
compares both with the full binary sum. It also
checks the path bounds, the cyclic strips, and the
two incidence ranks. The
[diagram checker](../scripts/jones-sparse-cycles.py)
tests the neighborhood condition. The
[Lean file](../Proofs/JonesForestNeighborhoods.lean)
checks the arithmetic including the Fibonacci induction.
The graph decomposition, path argument and application
of the color expansion are paper proofs.

~~~sh
python3 -S scripts/jones-forest-neighborhoods.py
python3 -S scripts/jones-sparse-cycles.py --self-test
~~~
