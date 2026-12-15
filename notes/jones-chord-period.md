# Bounded regions of chords and a common period for induced cycles

Here is a circle graph method for the
[remaining atom](jones-clique-separators.md#one-atom-carries-the-excess).
It gives a common integer length to the induced cycles that survive
modulo triangles. For the Jones obstruction, with independent
triangles, this reduces the analysis to periods 7, 8, 9 and 10.
The [nested pentagon bound](jones-nested-pentagons.md) also
settles period ten.

The first two results are about circle graphs. They do not assume
that the circle word is realizable by a plane curve with the given
crossings.

## Regions count cycles modulo triangles

**Region theorem.** Draw a finite set of straight chords with
distinct ends on a circle, avoiding triple intersection points.
Let \(G\) be the graph with these chords as vertices, joining two
if they cross. Consider the bounded faces of the chord arrangement
in the plane, **without** drawing the circle. Discard any such face
inside the geometric triangle cut out by three pairwise crossing
chords. The number of faces left is
\[
                \rho(G)-\operatorname{rank}(\partial_2),         \tag{1}
\]
where \(\rho\) denotes cycle rank and the columns of \(\partial_2\)
are the oriented triangle boundaries of \(G\). In fact over the
integers the quotient of the cycle group by the triangles is free,
with one generator per remaining face.

Moreover the coordinates of a cycle are its winding numbers around
one point in each remaining face. Follow a walk on the chords
by changing chords at their intersection and moving along each
chord from the preceding intersection to the next.

**Proof.** Subdivide the chords at their intersections. To compare
this plane graph with \(G\), separate the two strands at each
crossing and insert an edge between the two new points. Contracting
these inserted edges gives the plane graph. Contracting the chord
segments instead gives \(G\). Both contractions are of forests,
so the cycle groups are identified integrally. Explicitly, in a
contracted tree the flow on the incident edges determines the
flow on the tree uniquely by balance, working from its leaves.
The identification gives exactly the rule for walks above.

The oriented boundaries of the bounded faces are an integral cycle
basis of the plane graph. For instance take the winding number of
a cycle in each complementary face, zero in the unbounded face.
The jump across an edge recovers its coefficient. A triangle of
\(G\) corresponds, up to orientation, to the sum of all the face
boundaries inside its geometric triangle.

For the converse, fix a geometric triangle on chords \(x,y,z\).
Every other chord meeting its interior crosses two of the three
sides, since its endpoints lie on the circle. In the graph these
other vertices each have at least two neighbors on \(x,y,z\).
The graph on all these vertices and the three original ones has
its cycles spanned integrally by triangles. In a cycle, replace any
edge between two other vertices by the two steps through a shared
neighbor on \(x,y,z\), which exists by intersection of two sets
of size at least two in a three-set. This changes the cycle by
a triangle. Then each excursion from the original three vertices
through a single other vertex reduces to a triangle edge or cancels.
What remains is on \(x,y,z\). In particular the boundary of **each**
face inside the geometric triangle lies in the triangle span.
This proves the claim even when different geometric triangles overlap.

One can always choose the endpoints in general position without
changing their cyclic order. In particular (1) is independent of
the choice, and the same count works over every field. For a graph
with independent triangles it is simply \(\rho-t\), where \(t\)
is their number.

## The period when one region remains

**Period theorem.** Suppose \(G\) is connected and \(K_4\)-free,
every edge belongs to a triangle, and (1) equals one.
Orient the circle. There is a
direction and a length in \(\{1,2\}\) on each edge and an integer
\(K\ge6\) with the following properties.

* There is a function \(h:V(G)\to\mathbb Z/K\) increasing by the
  indicated length on every directed edge. Every triangle has
  vertices in three consecutive levels, with two length-one steps
  and their length-two shortcut.
* Every induced cycle nonzero modulo the triangles, followed in
  the positive sense around the remaining face, is directed and
  has total length \(K\). In particular it has between
  \(\lceil K/2\rceil\) and \(K\) edges.
* For such a cycle on \(k\) chords, use the
  [cyclic order of the short arcs](jones-chord-heights.md#the-two-descents).
  If \(b\) rim edges point backwards in the cyclic **triangle**
  directions of that proof, then
  \[
                          K=k+b .                                \tag{2}
  \]
  Thus there is a way to compute \(K\) from a word alone.

**Proof.** Choose a point \(P\) in the remaining face. View each
chord from \(P\). The directions of its points form a closed angular
interval of length strictly less than \(\pi\), with endpoints in
the same circle order as the ends of the chord. For two crossing
chords the intervals overlap, and neither contains the other since
their ends alternate. Direct the graph edge from the interval
starting first to the one starting second, unwrapping their union
on a line in positive order.

In every triangle the three intervals have a common point.
Indeed \(P\) lies outside the closed geometric triangle, so the
directions of its three vertices lie in an open semicircle.
The middle direction meets all three sides. Unwrap the three
intervals about this direction. Their starts have some order
\(x,y,z\), and their ends have the same order. Their cyclic
word is \(xyzxyz\). The angular directions are therefore
\(x\to y\to z,\ x\to z\). Give the first two edges length one,
the shortcut length two. The lengths are consistent on shared edges.
The [cyclic triangle directions](jones-chord-heights.md#an-integer-height-on-a-circle-graph)
are well defined there. Length one means the angular direction
agrees with that direction, length two that it disagrees.

Extend the lengths by sign on reversed edges. The circulation on
every triangle is zero by \(1+1=2\). By the region theorem, the
circulation on any cycle equals an integer \(K\) times its winding
number about \(P\).

An induced cycle on \(k\ge4\) chords gives a simple polygon when
followed as a walk. Nonconsecutive sides lie on disjoint chords
and consecutive ones meet just at their common corner. The polygon
is convex. Indeed the continuation of any side in either direction
cannot hit another side, by the same nonintersection condition.
Thus the line of each side has the rest of the boundary on one side,
so is a supporting line. An induced cycle nonzero in the quotient
therefore encloses \(P\), and has winding number one in positive
order. Conversely a polygon avoiding \(P\) in its interior gives
zero in the quotient.

Follow an enclosing polygon in positive order. Along each side the
angle at \(P\) increases. The positive directions along its supporting
chords give the order of the starts of the angular intervals at
a corner. More explicitly, on two successive sides \(x,y\), the
corner lies inside both intervals. The start of \(y\) lies on the
part of the circle cut off by \(x\) away from \(P\), whereas the
end of \(y\) lies on the same side of \(x\) as \(P\). Thus the edge
is \(x\to y\). These cut-off arcs are exactly the short arcs in the
restricted word, since the nonneighboring sides lie on the interior
side of each supporting line. This proves directedness and (2).

Some induced cycle has nonzero winding since all cycles are sums
of induced cycles, obtained by splitting along chords, and the
unique remaining face gives a generator. Thus \(K\) is positive
and at least four. Integrating signed lengths from a fixed vertex
now gives the desired function modulo \(K\).

In fact there is a directed simple cycle through all \(K\) levels
using only unit steps. Take any directed enclosing induced cycle
and replace each length-two edge by the other two sides of one of
its triangles. All the intermediate levels are distinct, so the
resulting walk has no repeated vertex except the return to its start.

## The lower bound and a formula using a spanning tree

In fact \(K\ge6\). Take an enclosing induced cycle. In an enclosing
square there cannot be three forward edges. The middle of three
would have a triangle on it. By the
[gap rule](jones-chord-heights.md#the-two-descents) its third chord
either meets only three rim vertices, forcing one of the adjacent
edges backwards, or is a hub. A hub makes the rim zero modulo
triangles, also impossible. Thus such a square has length at least
six in the new weights. An enclosing pentagon cannot have five
forward edges. A third chord for edge \(i,i+1\) would have to
run from \(q_i\) to \(p_{i+3}\) in the same gap notation, since
seeing either flanking vertex would reverse the corresponding
edge. These five chords would interlace pairwise, since their gaps
are opposite in the cyclic list of ten gaps. This contradicts
absence of \(K_4\). Longer cycles already give the required bound.

Here is a formula requiring neither a drawing nor enumeration of
induced cycles. Use the signed increments \(w\) from
[chord heights](jones-chord-heights.md#an-integer-height-on-a-circle-graph).
Choose a starting gap. On an edge in cyclic **triangle** direction,
use \(+1\) if the tail has the earlier first occurrence and \(-2\)
otherwise. Extend by sign. These increments have zero circulation
on every triangle. On an enclosing induced cycle in positive order
their circulation is \(k+b-6=K-6\), by the two descents. The
calculation may start in any gap. Moving the starting gap past
one rim letter moves its first occurrence from before both its
neighbors to after both of them, since they interlace it.
Exactly one of those two edge comparisons was a descent before
this reversal and one is a descent after it.

By (1) every circulation of \(w\) is a multiple of \(K-6\),
and this value occurs. Integrate \(w\) along an arbitrary spanning
tree from a root, obtaining potentials \(p_v\). Then
\[
           K=6+\gcd_{xy\in E(G)}
                         |p_x+w(x,y)-p_y| ,                      \tag{3}
\]
with gcd zero for a list of zeros. Indeed the discrepancies are
the circulations on the fundamental cycles, an integral cycle
basis. Once the directions and graph are known, this needs only
a tree traversal and one pass over the edges.

## Application to Jones detection

Suppose every negative crossing interlaces just two crossings,
both positive. Assume that the triangles of the graph on pairs
are independent in the binary cycle space. By the
[clique separator reduction](jones-clique-separators.md) a remaining
counterexample to detection would have a connected interlacement
summand with an atom \(Q\) of cycle rank \(t+1\), every edge
in a triangle, and a wheel. Here \(t\) counts triangles in \(Q\).
In particular \(Q\) meets the hypotheses of the period theorem.
At this rank an induced pentagon cannot lie in the triangle span
by [plane parity](jones-cycle-edge.md#which-cycles-need-to-be-counted).
An induced square in the span has two forward edges and can be
covered by the [five-vertex estimate](jones-chord-heights.md#paying-for-the-squares).

We claim only \(7\le K\le10\) needs to be considered.

* If \(K>10\), neither a square nor a pentagon can enclose \(P\).
  The score \(R_{60}\) of the atom is therefore nonpositive.
* If \(K=6\), every enclosing square has \(8-K\ge2\) forward
  edges. The same square estimate applies, since it only needs
  two such edges. For an enclosing pentagon the number of forward
  edges would be four. This is impossible by
  the [eight-chord proof](jones-cycle-edge.md#which-cycles-need-to-be-counted),
  which needs just the directions, absence of \(K_4\), and the
  restricted support parity.
  Thus \(R_{60}\le0\) in this case as well.

The [upper rank inequality](jones-wheel-blocks.md#reduction-and-the-upper-rank)
excludes both cases by degree five of \(V(e^h)\).
For the remaining periods, here are all possibilities for an
enclosing short cycle. Entries count unit steps, or forward edges.

| Period | Square | Pentagon |
|---:|---:|---:|
| 7 | 1 | 3 |
| 8 | 0 | 2 |
| 9 | impossible | 1 |
| 10 | impossible | 0 |

All the squares which do not enclose \(P\) can still be covered
within the five-vertex estimate. Every remaining positive term
therefore comes from a directed cycle in this table.

## Examples and verification

For \(k\ge7\), concatenate the pairs \(i,(i-2)\bmod k\) in
increasing order of \(i=0,\ldots,k-1\). This gives the square of
the \(k\)-cycle, with one triangle on each consecutive triple.
The edges at distance two belong to just one triangle, so the
triangles are independent. There are \(2k\) edges and the
quotient has rank one. The unit cycle generates the quotient since
all distance-two edges can be eliminated by their triangles.
Applying (3) gives \(K=k\). Indeed away
from the wrap the unit edges have increment one, and closing the
unit cycle gives two descents, each changing one to minus two.
For \(k=6\) interchange the two letters within each pair at
\(i=2,5\), dropping the two corresponding shortcuts. This gives
an example of period six. The examples here are circle graphs
without any assumption of a classical knot diagram.

The [checker](../scripts/jones-chord-period.py) puts the ends
in strictly convex position at \((t,t^2)\) for successive powers
of two. It uses integer cross products, rejects triple crossings
and distinguishes cells by their signs at the chord lines.
Every bounded cell has a crossing as a corner and the cells
touching the outside are identified from the two sides of each
endpoint. For each triangle, the signs of its three opposite
vertices determine exactly which cells are inside. In examples
with one remaining cell the checker reconstructs the angular
directions, verifies the levels, and compares with (3) under
all changes of starting gap and reversal.

The [diagram checker](../scripts/jones-sparse-cycles.py) can use
(3) before splitting along clique separators. When the edges
belonging to triangles have cycle rank \(t+1\), one of their
components has one remaining face and the others have none.
The other components contribute zero discrepancies to the gcd.
The proof of the short cycle test applies directly to the first
component, since every edge outside the triangles is then a bridge.
The checker reports the period when it uses this step, for example
ten in the [pentagon with attachments](jones-clique-separators.md#an-example-requiring-different-structural-tests).
All theorems here are paper proofs.

~~~sh
python3 -S scripts/jones-chord-period.py
~~~
