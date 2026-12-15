# Two Jones derivatives when every negative crossing meets two positives

For a knot diagram let \(v_2=-V''(1)/6\), the quadratic
Conway coefficient, and let \(v_3\) have the
[normalization of Fiedler's formula](jones-two-negative-minimum.md#a-directed-graph-and-a-count-of-positive-triples).
Both vanish if \(V=1\). Adjacency always means interlacement
of crossings in the Gauss word.

**Theorems (paper).**

* In every positive diagram,
  \[
                          v_3\ge 4v_2 .                            \tag{1}
  \]
  Equality holds precisely for disjoint unions of triangles,
  four-cycles and isolated vertices in the interlacement graph.
  This sharp comparison is in the setting of
  [Stoimenow, §7](https://www.numdam.org/item/ASNSP_2003_5_2_2_237_0.pdf#page=34).
  For connected interlacement there is a stronger
  [sharp bound \(v_3\ge8v_2-4\)](jones-positive-comparison.md).
* Suppose every negative crossing is adjacent to exactly
  two positive crossings and to no other crossings. Its two
  neighbors form a pair. The distinct pairs are disjoint.
  Between different pairs either all four edges are present
  or none. Join the pairs with all four edges to form a
  graph \(G\). If \(G\) has no triangles, **(1) still holds**.
  More generally we will prove \(v_3\ge4v_2-4t(G)\), where
  \(t(G)\) counts triangles.
  The [cycle rank obstruction](jones-positive-comparison.md#a-cycle-rank-obstruction)
  bounds the number of independent cycles by \(t(G)+1\)
  for Jones one on each connected summand.
* **If \(G\) has no edges, Jones one implies the unknot.**
  In fact \(v_2=v_3=0\) suffices. This allows arbitrarily
  many negative classes and arbitrarily many crossings per
  class. In particular a [single negative class](jones-one-negative-class.md)
  meeting just two positive crossings suffices for detection.
  By mirroring, the signs can be exchanged throughout.
* If \(G\) has no triangles, for Jones one we give a
  [reduction to a tree or a single cycle with trees attached](#the-remaining-graphs).
  This refers to connected interlacement after the usual
  erasures. The tree or cycle has one vertex per negative
  class, and the proof prescribes all negative lengths up
  to a choice of one vertex in the tree case.
  The [full Jones calculation](jones-sparse-cycles.md)
  completes detection in this entire triangle-free case.
  With [exactly one triangle](jones-sparse-triangle.md) the
  first five derivatives suffice on a reduced connected
  summand.

## Counting on a positive subword

We use the two [Gauss counts](jones-two-negative-minimum.md).
For clarity we prove (1) for a slightly larger class of words
to allow taking subwords later. Direct \(i\to j\) when the
overpass of \(j\) falls between the overpass and underpass
of \(i\) in cyclic order, for each linked pair. Assume

1. indegree equals outdegree at every vertex,
2. nonneighbors have an even number of common neighbors.

These hold for positive diagrams by signed balance and
the [plane word test](jones-two-negative-minimum.md#planarity-rules-out-the-longer-cycles).
For a positive word we define \(2v_2\) by counting edges for
which the first visits to their ends are one over and one
under, the [symmetrized Polyak–Viro formula](https://www.numdam.org/item/ASNSP_2003_5_2_2_237_0.pdf#page=23).
Call these edges mixed. Changing the basepoint past a visit
toggles the incident edges between mixed and unmixed.
Exactly half are mixed by balance at that vertex when
starting there, so the count is unaltered. Write \(v_3=E+T\)
with \(E\) the number of edges and \(T\) the number of
triangles and forks. A fork has two edges, both directed
into the middle or both out, and no edge between the ends.

### Removing a pair

Suppose a vertex \(w\) has degree two and its two neighbors
\(i,j\) are not linked. Then they have identical neighborhoods.
Indeed every other vertex is a nonneighbor of \(w\), so
it sees both or neither. Denote the common neighborhood by
\(H\) and its size by \(2h\).

At **every** vertex of \(H\) the two edges to \(i,j\)
point in opposite directions there. This is balance at
\(w\). Start just before the overpass of \(w\), so \(i,j\)
have opposite first-visit types. Any other member of \(H\)
has both visits on one side of \(w\) and encloses one visit
of each of \(i,j\) on that side. These visits have opposite
types as well. Thus removing the two names preserves balance.
It also preserves the common-neighbor parity condition, since
a pair of remaining vertices loses zero or two common neighbors.

In this basepoint convention exactly one of the two edges
from each member of \(H\) to \(i,j\) is mixed. The decrease
in \(v_2\) is \(h\). The decrease in \(v_3\) is at least
\[
                        4h+4\binom h2 .                          \tag{2}
\]
Indeed \(4h\) edges disappear, and at each of \(i,j\) any
two incoming or any two outgoing neighbors give a fork
or triangle. There is no duplication since these triples
use just one of \(i,j\). Equality in the comparison of the
**decreases** \(v_3\) and \(4v_2\) requires \(h=1\) and
no such extra triples at all. The two vertices of \(H\)
then cannot be adjacent, and neither can have a neighbor
outside \(H\cup\{i,j\}\). An edge to such a neighbor
would make a fork with one of the two oppositely directed
edges to \(i,j\). Thus the deleted pair belongs to an
isolated four-cycle.

### The remaining degrees

We can now induct on the number of vertices. By (2) we
need only handle words where every degree-two vertex lies
in a triangle. At a vertex write \(h\) for the outdegree,
also the indegree. Let \(r,s\) count the mixed edges in
these two directions, respectively. Every pair of mixed
edges of the same direction at a vertex contributes to \(T\).
In a triangle only one vertex can be of different first-visit
type from the other two, so no triangle is counted twice.

Writing \(f(j)=\binom j2-j\), we have therefore counted
at least
\[
                     \sum_i (h_i+f(r_i)+f(s_i))                 \tag{3}
\]
toward \(v_3-4v_2\). Indeed \(\sum h_i=E\) and \(\sum(r_i+s_i)\)
counts each mixed edge twice. Since \(f(j)\ge-1\), the only
possible negative term is minus one at a vertex of degree
two with both edges mixed. Its neighbors are linked. The
resulting triangle was not counted in (3), because those
two edges have opposite directions at this vertex and
the remaining edge is unmixed. These extra triangles are
distinct for distinct deficits. This proves (1).

If some vertex has degree at least four, choose the basepoint
at its overpass. Now \(r=0\) there, so (3) has a strictly
positive contribution left over after paying all deficits.
Thus equality requires just triangles and isolates at this
stage. Conversely a triangle has cyclic orientation by
balance, two mixed edges and \(v_3=4\). A four-cycle has
cyclic orientation, two mixed edges and \(v_3=4\) as well.
For the mixed count on the latter, use the pair removal
at either vertex. This finishes the induction.

## Several negative classes

Use a vertex \(i\) of \(G\) for each distinct pair
\(H_i\). Put \(b_i>0\) for the number of negative crossings
with this neighborhood. Nonneighbors have an even number
of common neighbors, so two negative crossings cannot have
just one common neighbor. This proves disjointness. As in
the pair removal, any other positive vertex sees both
members of \(H_i\) or neither, proving the assertion about
edges between pairs. Let

* \(\chi_i\in\{0,1\}\) indicate an edge inside \(H_i\),
* \(S_i\) be the set of positive common neighbors of that
  pair, \(s_i=|S_i|\),
* \(D_i=b_i-s_i-\chi_i\), an even number by even degrees,
* \(J\) be the positive word left after removing all the
  pairs and all the negatives, and \(m=|E(G)|\).

At each common neighbor, positive or negative, the directions
to the two members of \(H_i\) are opposite. For a negative
neighbor this is signed balance. Start at its overpass to
prove it for every other common neighbor exactly as in the
pair removal. This proof works also if the members are
adjacent. Deleting the pair together with all its negative
neighbors preserves signed balance on the rest and preserves
the parity test for nonneighbors. Hence \(J\) satisfies the
hypotheses of (1).

The counts we need are
\[
 \begin{split}
 2v_2 &= 2v_2(J)-\sum_i D_i-2m,\\
 v_3 &\ge v_3(J)+\sum_i(D_i^2/2-D_i)-4m-4t(G).
 \end{split}                                                     \tag{4}
\]
For \(v_2\) take the mixed-edge count with each edge weighted
by the product of its two signs. This is still independent
of basepoint by signed balance. Remove one pair together
with its \(b_i\) negative neighbors. Starting at such a
negative, the pair has opposite first-visit types. Each
external neighbor thus contributes one mixed edge and the
internal edge contributes if present. The net removed count
is \(s_i+\chi_i-b_i\). Repeating this, subtract two per
edge of \(G\) because the first pair removed at that edge
takes its two vertices out of the other common neighborhood.

For \(v_3\) start with \(v_3(J)\) and make the following
counts for each pair.

1. Its positive edges contribute \(2s_i+\chi_i\). These
   counts duplicate four edges for each edge of \(G\).
   Edges between the signs contribute zero in Fiedler's
   formula and there are no negative-negative edges.
2. With both members of \(H_i\) and a common neighbor the
   total contribution is \(\chi_i(s_i-b_i)\), by the
   opposite directions at every common neighbor.
3. At one member \(u\) of \(H_i\), look at its neighbors
   except for the other member. Let \(a,c\) be the signed
   sums of the ones directed out and in at \(u\). Take
   the signed products for every pair in the same direction.
   These are genuine fork or triangle contributions, totaling
   \[
        \frac{a^2+c^2-s_i-b_i}{2}
        =\frac{(s_i-b_i)^2+\chi_i}{4}-\frac{s_i+b_i}{2}.
   \]
   Indeed \(a+c=s_i-b_i\) and \((a-c)^2=\chi_i\) by signed
   balance before excluding the other member. Count this
   at both members.

The sum assigned to \(i\) is exactly \(D_i^2/2-D_i\).
Every triple involving a negative has been included with
its correct sign. Indeed a negative can be a center only
between its own two neighbors, and can be an endpoint
only at a center in its own pair. It remains to check
the multiplicities of positive triples.

Forks have only one center. A triangle containing a whole
pair is already counted in 2 and cannot be counted at the
third vertex in 3 by the opposite directions. A triangle
with only one vertex in the pairs has at most one possible
count in 3. For the other triangles group the choices of
members of each participating pair.

* With two distinct pairs and one vertex in \(J\), the
  existence of one such triangle gives all four choices.
  Each center in a pair counts one of the two choices
  from the other pair, because they give opposite directions.
  This accounts for exactly four in total.
* With three distinct pairs forming a triangle of \(G\)
  there are eight choices. Each of the six centers counts
  two choices, giving twelve in total. Subtract four.

All omissions now have positive sign, proving (4).
In particular
\[
 v_3-4v_2+4t(G)\ \ge\
 v_3(J)-4v_2(J)+\sum_i D_i(D_i+2)/2\ \ge\ 0 .                   \tag{5}
\]
The evenness of \(D_i\) is essential in the last step.
In fact, each pair meeting a connected component of \(J\)
with at least one edge adds at least four to the right
side, once for each such component. See the
[exact count of missed triples](jones-sparse-triangle.md#interlacing-positives-outside-the-pairs).

## The remaining graphs

Suppose \(v_2=v_3=t(G)=0\). Equality holds throughout
(5), so \(D_i=0\) or \(-2\) for each pair. Equality must
also hold in the positive triple counts. We explain two
consequences.

* If a vertex of \(J\) sees \(H_i\), every vertex of
  its connected component in \(J\) sees \(H_i\). Otherwise
  take an edge of \(J\) crossing this boundary. At its
  endpoint inside \(S_i\), one of the opposite directions
  to \(H_i\) gives a fork with the edge. This positive
  fork with center in \(J\) was not counted.
  Moreover such a component has no edges. On every edge
  of it the two directions at a fixed \(u\in H_i\) to
  the ends must agree, or the triangle on those ends
  and \(u\) would have been missed in 3. Thus all its
  members have the same direction at \(u\). Start the
  word at the overpass of \(u\). All those members have
  the same first-visit type, so the edges inside the
  component run forward in first-visit order. This is
  incompatible with balance in \(J\) unless it is a
  singleton.
* If a vertex in \(J\) sees two pairs, they must be
  adjacent in \(G\). Otherwise one can take a neighbor
  in each pair with the same direction at that vertex,
  again giving a missed fork. Thus a vertex in \(J\)
  sees at most two pairs by triangle-freeness.

**No edges in \(G\).** Here (4) forces \(v_2(J)=0\)
and every \(D_i=0\). By equality in (1), \(v_3(J)=0\),
so \(J\) has no edges. Every neighbor from \(J\) of
\(H_i\) now has exactly that neighborhood. Cancel these
\(s_i\) positive crossings with as many negatives by
[geometric erasure](jones-seifert-flow.md#simplifying-the-actual-knot).
There are \(b_i-s_i=\chi_i\) negatives left in that
class. The residual components are isolated vertices
and triangles with one negative crossing. The latter
give a two-strand three-crossing closure with one
crossing switched, an unknot. This proves detection.

**Connected, reduced case.** Suppose some negative crossings
remain, there are no isolated vertices or opposite-sign
equal rows, and the full interlacement graph is connected.
Every vertex of \(J\) now sees exactly two adjacent pairs.
Indeed a component avoiding the pairs would be separate,
and a singleton seeing just one pair would have the same
neighbors as a negative. Thus \(G\) is connected. With
\(a_{ij}\) the number of these positive vertices on an edge
\(ij\) of \(G\), all remaining lengths are as follows:
\[
 b_i=2\deg_G(i)+\sum_{j\sim i}a_{ij}+\chi_i+D_i,\qquad
                  |\{i:D_i=-2\}|=m .                            \tag{6}
\]
The count follows from (4) since \(J\) is edgeless.
Thus \(G\) is a tree with one \(D_i=0\) or has exactly
one cycle with every \(D_i=-2\). The diagram genus is the
number of pairs. Indeed the rows represented by one member
of each pair and one negative per pair have an invertible
principal submatrix with blocks \(G,I;I,0\) over the binary
field. The other member differs by \(\chi_i\) times the
corresponding negative row. Each row for a vertex on \(ij\)
is the sum of those two negative rows. The
[interlacement rank](jones-seifert-flow.md) is therefore
twice the number of pairs.

For the component assertions, separate interlacement
components give connected summands. In the Gauss word
the names of a connected component cut the circle into
gaps. Any chord avoiding the component has both ends in
one gap. Otherwise its two arcs separate members of the
component with no edge across, since none can cross that
chord. Each nonempty gap thus gives a subarc with no
crossings with the rest of the diagram. A regular
neighborhood of its projection, filled on the sides away
from the complementary arc, gives the connected sum disk.
Iterate. In particular Jones one forces Jones one on each
component by the [unit argument](jones-singleton-cut-unit-factors.md).
One may also perform erasures first. Cancelling a negative
crossing with a positive of equal row removes no neighbor
of any remaining negative crossing.

## Sharpness and verification

A single triangle of \(G\) can cost the full four in (5).
Take the word \(12341234\). For each \(i=1,2,3\) replace
its first visit by
\[
           x_i\,y_i\,z_i\,u_i\,v_i\,z_i\,y_i\,x_i
\]
and its second by \(v_i\,u_i\). All \(x,y,z\) are negative,
all other names positive. Here \(H_i=\{u_i,v_i\}\), \(b_i=3\),
\(\chi_i=0\) and \(J\) consists of name 4. In the plane
word test one can take diagonal zero on the pairs and one
elsewhere. Indeed a member of a pair and name 4 have four
common neighbors, the edges between pairs have three, and
the edges to negatives have none. All nonedges have an even
count and all degrees are even. This proves realizability
as well. Attach disks along the circles of both complementary
smoothings to the graph of the word. Each edge has two sides
and at each vertex the two matchings together give a circle
as link, with the original passages opposite. The resulting
closed connected surface has Euler characteristic two by the
[nullity formula](jones-two-negative-minimum.md#planarity-rules-out-the-longer-cycles)
and idempotence. Thus it is a sphere. There are no missed
triples, so \(v_2=0,v_3=-4\).

The [checker](../scripts/jones-sparse-negative.py) takes a knot
braid or signed Gauss word as in the
[two-negative calculation](jones-two-negative-minimum.md#checks-and-scope).
It reports the pairs by crossing name and indexes them **from
zero** in the edge list. The self-test compares both derivatives
with the actual Jones polynomial on positive diagrams, erasures,
a tree, a four-cycle and the example above.

~~~sh
python3 -S scripts/jones-sparse-negative.py --self-test
python3 -S scripts/jones-sparse-negative.py --gauss -1 2 3 -1 2 3
~~~

[Lean](../Proofs/JonesSparseNegative.lean) checks the local
inequalities in (3), the signed pair identity, the summation
in (5) and the two possible deficits at equality. All graph
counts and the knot arguments are paper proofs.
