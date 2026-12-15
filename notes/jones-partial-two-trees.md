# Jones detection when the graph on pairs has no K4 minor

**Theorem (paper).** Let each negative crossing of a
classical knot diagram interlace exactly two crossings,
both positive. Form \(G\) on the distinct pairs that
occur as these neighborhoods, joining two pairs when
their members interlace. If **\(G\) has no \(K_4\)
minor**, then \(V_K=1\) implies \(K\) is the unknot.

A minor is obtained by deleting vertices or edges and
contracting edges. Equivalently here, \(G\) is a partial
2-tree. An easy test is to remove a vertex of degree at
most two, first joining its two neighbors if there are
two. Repeat. The test succeeds if it empties the graph.
The hypothesis is on the original diagram. There is no
condition on the other positive crossings.
The [forest neighborhood theorem](jones-forest-neighborhoods.md)
extends both conclusions below to graphs containing
no wheel as a subgraph, including some with \(K_4\) minors.

This allows arbitrarily many triangles to share an edge.
It includes, for instance, every graph formed from an
edge by adding new vertices adjacent to the two ends of
an existing edge, and every subgraph of such a graph.
It also gives the following sharp result, as in the
[edge-disjoint case](jones-pair-twins.md).

**Corollary.** For connected interlacement and one
through fourteen triangles in \(G\), some coefficient
of \(V_K(e^h)-1\) through degree five is nonzero.
A [fifteen-triangle example](jones-triangle-tree.md#fifteen-triangles-suffice-for-cancellation)
in this class first differs in degree six.

The key new terms are the interactions of several
triangles along shared edges. A triangle added to such
an edge gives both a square and a five-edge graph on
the same vertices. At the next order we group all the
terms on each five-element set. The combined signs
are useful even when there are many more short cycles
than independent cycles. This note proves the coefficient
formula and the upper cycle rank case. The
[block estimates](jones-two-tree-blocks.md) finish
the lower rank case.

## Graph facts

A 2-tree starts at one edge. Each step adds a vertex
joined to both ends of a previous edge. Use *block* for
a maximal 2-connected subgraph or a bridge. The
incidence graph of vertices and blocks in a connected
graph is a tree. Indeed a cycle of incidences would
combine distinct blocks into a larger 2-connected graph.

Here are elementary details of the elimination test.
In a 2-connected graph without a \(K_4\) minor, for
any prescribed edge there is a vertex of degree two
outside its endpoints. This holds for a triangle.
A 3-connected graph on at least four vertices contains
a \(K_4\) minor. Take a shortest cycle, which cannot
use every vertex since the minimum degree is three.
A component off it attaches in at least three places.
Contract the component and the intervals around
the cycle to get the minor. Otherwise split along
a separating pair \(x,y\). Each component of the
complement meets both. Take one avoiding the prescribed
edge's ends outside \(x,y\), keep it and \(x,y\),
and add the edge \(xy\). This graph is a minor, using
a path on the other side. It is still 2-connected,
since a path after any one vertex deletion can have
its excursions outside replaced by \(xy\) or removed.
Apply induction prescribing \(xy\).

Using an end block gives a vertex of degree at most two
in general. Each elimination yields a minor. Conversely
a model of \(K_4\) by four disjoint connected pairwise
adjacent vertex sets survives elimination. A removed
vertex cannot be a singleton set of the model, and
the added edge preserves connectivity and adjacency.
Thus any order works. When reversing the elimination
one can retain the added edges and, if necessary,
complete sets of fewer than two earlier neighbors to
an edge, starting with the first two vertices. This
also proves the partial 2-tree characterization.

Write \(\rho=|E|-|V|+g\) for the cycle rank on \(g\)
components and \(t\) for the number of triangles.
The triangles are independent over \(\mathbb F_2\):
without filling any edges, removing a vertex of degree
at most two removes at most one triangle, with a private
edge at that step. Thus \(\rho\ge t\). We need more
detail when equality is nearly attained.

* At \(\rho=t\) every block is a 2-tree. In a block
  with at least three vertices, remove a degree-two
  vertex. The graph stays connected and loses one
  independent cycle, so the two neighbors were adjacent.
  Deleting the vertex leaves a 2-connected graph or
  an edge, since the edge between the neighbors
  replaces any path through the vertex. Induct.
* At \(\rho=t+1\) there is exactly one induced cycle
  of length at least four, called a hole. All but one
  block are as above. In the exceptional block remove
  degree-two vertices with adjacent neighbors until
  one with nonadjacent neighbors \(u,v\) is removed.
  The remaining graph is connected of rank equal to
  its triangle count. The path between \(u,v\) through
  the blocks must enter and leave each at adjacent
  vertices. Indeed in a 2-tree any two nonadjacent
  vertices are separated by an edge's endpoints:
  take the edge on which the later vertex was added.
  Later additions cannot join the two sides. An
  exterior path between the vertices now gives a
  \(K_4\) minor, by contracting each side to one
  vertex and using the exterior path to join them.
  Each side meets both endpoints by 2-connectivity.
  This proves the claimed adjacency. Thus the induced
  path from \(u\) to \(v\) is unique, and gives the
  sole hole. Reversing the other deletions adds no
  holes.

## Reduction to the color calculation

Use [connected summands](jones-sparse-negative.md#the-remaining-graphs).
The [earlier theorem](jones-pair-twins.md) covers a
summand without shared edges between triangles.
Hence suppose at least two triangles share an edge
and assume \(c_2=c_3=0\) in
\(V_K(e^h)=1+\sum_{j\ge2}c_jh^j\).
Use \(H_i\) for the pair at \(i\), \(b_i\) for its
negative multiplicity, \(\chi_i\) for its internal
edge bit, and \(l_i\) for the number of neighbors
outside the pairs among the positives. Put
\[
           x_i=(2\deg(i)+l_i+\chi_i-b_i)/2,\qquad r_i=x_i-1 .
\]
The graph \(J\) consists of the outside positives.
The support of a vertex in \(J\) is the set of pairs
it sees.

We detail the use of earlier reductions, especially
where an edge in several triangles makes a difference.
The [variation identity and twin proof](jones-pair-twins.md#strategy-and-notation)
use only \(\rho\ge t\) through the classification
of the seven-vertex component. Promoting twins adds
a leaf or an isolated vertex on pairs, preserving the
hypothesis. Use that reduction first. Let \(d\) count
independent cycles among the links on components
of \(G\). A component with edges in \(J\) meeting
\(k\) pairs gives \(k-1\) links from a tree on those
pairs. Every nonedge within supports gives one link
per two occurrences. Then
\[
       (\rho-t)+d+\sum_i r_i(r_i-1)/2\le 1 .                     \tag{1}
\]
If a large outside component survives it is the
[seven-vertex case](jones-pair-twins.md#classifying-a-remaining-large-component),
with \(d=0,\ \rho=t,\ r_i\in\{0,1\}\).

Apply the [leaf and path substitutions](jones-pair-components.md#erasures-and-pairs-without-negatives)
to the small components with disjoint attachments.
They add leaves or paths of length three. Postpone
one overlapping component if present. Its
[uniqueness and color substitution](jones-overlapping-pairs.md#there-is-only-one-overlap)
also require only (1) and the checkerboard bits.
All unexceptional links in this case form a tree
after omitting the redundant overlap link. Thus one
adds a vertex \(o\) of \(r_o=2\) adjacent to \(i,j\),
with at most one more bridge to a mark. When \(ij\)
was present the new vertex is a tip of **one** new
triangle, even if the edge already belongs to many
triangles. Otherwise this is a path joining components.
Only the old edge \(ij\) can have a subtracted label.

Without an overlap use the
[graph of joins](jones-pair-components.md#the-graph-of-joins).
The count of missing pairs there applies. Across
components a nonclique support of size at least three
is still a triple, with the same two or three missing
edges as in that proof. Inside one component there
may be a single missing pair \(uv\), occurring twice,
and \(\rho=t\) before inserting the redundant link.
The graph is chordal, meaning it has no holes. Two
common neighbors of \(u,v\) must be adjacent, and
there are at most two since there is no \(K_4\).
The supports containing \(uv\) can now have size up
to four. We treat them below. All clique supports
have size at most three.

Use [the two-edge paths and the star](jones-pair-components.md#replacing-the-links).
In particular with three missing edges a single copy
of the triple is still impossible by the checkerboard
minor argument, and two copies give a star with
\(r_o=2\). For two missing edges the
[correction](jones-pair-components.md#two-missing-edges) becomes
\[
                  3k(a-1)+6k\eta                                \tag{2}
\]
in degree five, with zero in degree four. Here \(k=1,2\)
counts copies, \(a\) is the odd length on the present
edge and now \(\eta\) counts **all** triangles through
that edge. The calculation adds independently for
each fourth vertex. Two extra vertices cost at least
six orders. The two inserted paths give a pentagon
and the added vertices are both marks.

After all the substitutions, use \(n,m,t\) for the
new numbers of vertices, edges and triangles. The
graph is connected. The [two counts](jones-pair-components.md#erasures-and-pairs-without-negatives)
give \(\sum x_i=m,\ \sum x_i(x_i-1)=2t\), with the
[seven-vertex modification](jones-pair-twins.md#summing-the-seven-crossings)
when indicated. The alternatives are as follows.

1. At rank \(t+1\) all \(r_i\) are zero or one and
   there are \(t\) marks (values one). Either there
   is a single hole by the graph facts above, or
   deleting one new degree-two vertex with nonadjacent
   neighbors gives a connected graph of 2-tree blocks.
   Indeed when the excess was in \(G\) all further
   links were tree links. When it was in the links,
   remove an interior vertex on one path on that
   cycle. The path has length at least two and its
   new edges are in no triangles. For a path of length
   two its endpoints were a nonedge. All surviving
   links are bridges or parts of trees.
2. At rank \(t\) the blocks are 2-trees. Apart from
   zeros and ones there is one \(r_o=-1\) with \(t\)
   marks, or one \(r_o=2\) with \(t-3\) marks. In
   the seven-vertex case instead there are \(t-4\)
   marks and no exceptional \(r\).

In particular the final graph always has a vertex of
degree at most two in every nonempty subgraph, even if
the redundant path in case 1 produced a \(K_4\) minor.

## Terms through degree five

Use the [centered expansion](jones-many-triangles.md#the-reduced-color-sum)
and [path terms](jones-triangle-tree.md#rooting-at-the-zero-of-x).
Write \(a_e\) for the signed number of supports using
edge \(e\), including triples, and
\[
 b_\Delta=\sum_{e\subset\Delta}a_e-2k_\Delta
\]
where \(k_\Delta\) counts the copies of the triangle
label. Nonzero edge lengths are odd. We record all
changes needed to handle shared edges.

* Use the usual triangles, one- and two-edge paths,
  and the marked leaf terms, counting actual paths
  and attachments once each. The term \(-24\) for
  two triangles meeting at just a vertex applies
  even if other edges are present between the vertices
  of their union. For the length correction
  \(Q_a=3(a^2-1)/4\) on a nonzero edge, subtract
  \(8Q_a/3\) in degree five for **each** triangle
  through it.
* For every pair of triangles sharing an edge, called
  a diamond, use [the four-vertex calculation](jones-overlapping-pairs.md#the-extra-terms-of-a-diamond).
  On their union \(U\), with lengths \(b_1,b_2\),
  the extra terms in degrees four and five are
  \[
               (6,-96-9(b_1+b_2)+12\sum_{i\in U}r_i).           \tag{3}
  \]
  Count the triangles themselves separately. There
  is no \(K_4\), so each square with a chord belongs
  to just one such calculation. A triple correction
  can interact with one extra vertex through any one
  side. It cannot meet a vertex through all three
  sides. This justifies adding (3) for all diamonds.
* Each induced square gives
  \[
                  (18,24-3\sum a_e+36\sum r_i),                 \tag{4}
  \]
  summing its own edges and vertices.

### Two-connected selections on five vertices

There remain the pure centered edge products of
2-connected graphs on five vertices. Indeed a connected
selection of minimum degree two on at most five vertices
with a cut vertex must be two triangles sharing just
that vertex. By the [three-color rule](jones-many-triangles.md#other-cycles-and-their-intersections),
a selection of \(e\) edges has fifth coefficient
\(-(-2)^e/32\) times its number of proper three-colorings.

Group these by their **induced** graph on the five
vertices. There are at most seven edges by successive
removal of vertices of degree at most two.

| Induced graph | Degree five from its 2-connected selections |
|---|---:|
| Pentagon | 30 |
| Pentagon with one chord | −6 |
| Pentagon with two noncrossing chords | −18 |
| Pentagon with two crossing chords | −96 |
| \(K_{2,3}\) | −60 |
| \(K_{2,3}\) with the two degree-three vertices joined | −36 |

For completeness, without a spanning pentagon, a longest
cycle has length four. If it had length three, a path
with interior off it between two of its vertices would
give a longer cycle, and such a path exists by
2-connectivity. The fifth vertex sees two opposite
vertices on the square, giving \(K_{2,3}\). Only the
edge between the two centers can be added without
giving a pentagon.

A pentagon has 30 proper colorings. A pentagon with
one chord has 18, giving \(-36\) in addition to the
pentagon. Two noncrossing chords make a fan of three
triangles with six colorings. This gives
\(30-2\cdot36+24=-18\). The complete bipartite graph
has \(3\cdot8+6=30\) colorings. Joining its centers
leaves six, adding 24. Joining two of its three other
vertices instead makes the pentagon with crossing
chords. It has twelve colorings, two spanning pentagons,
four spanning pentagons with one chord, and a copy
of \(K_{2,3}\). Its total is
\(48+60-144-60=-96\).

Thus the same sum can be calculated by giving
\(30,-6,-18\) to each pentagon with zero, one,
two chords, and subtracting for each pair \(i,j\)
\[
 \big(60-24{\bf1}_{i\sim j}\big)
                   \binom{|N(i)\cap N(j)|}{3}.                  \tag{5}
\]
Only a hole of length five can give a positive total
on a five-element set. The diamond and five-vertex
terms used here are selections of edges, so a marked
leaf at a triangle is counted separately even when
its vertex has further neighbors in the induced graph.

### Restoring a missing pair inside a component

Suppose \(uv\) is the missing pair that occurs twice
inside one component. Temporarily replace each support
containing it by the divided weights on all its pairs.
Use a path \(u,p,v\) with \(r_p=1\) for the two copies
of \(uv\). Restore the genuine triples, including any
contained in a four-element support, with their full
multiplicities. For instance on \(u,v,x,y\) the
two triangles \(uxy,vxy\) share \(xy\). Keep the
total length of \(xy\) unchanged, subtracting its
duplicate pair label after including the two triples.
All lengths \(a_e\) count original occurrences and
dominate \(k_\Delta\) on each genuine triangle.

For every common neighbor \(x\) such that at least
one support contains \(u,v,x\), add
\[
                              (0,6).                             \tag{6}
\]
There are at most two such \(x\). This is the entire
remaining correction.

To verify (6), work before inserting the path, using
the [missing-edge calculation](jones-triangle-tree.md#restoring-the-triple-with-a-missing-edge).
For each \(uvx\), the two other lengths are odd.
Its multiplicity is one or two and gives (6) on
the three colors. An extra vertex with just two
neighbors on \(uvx\) must meet an ordinary side,
since another common neighbor of \(u,v\) would
also see \(x\). The first order of the correction
bracket cancels separately at agreement and disagreement
on either ordinary side. A new possibility is a vertex
\(y\) seeing all three. At leading order, with all
three colors active, sum at active \(y\) using the
three-color rule. The product of the three edge
kernels at order zero is the product of signs,
positive on equality and negative otherwise, after
the usual permutation on one side. Its sum over
the three choices of color at \(y\) is \(-1\)
both for three equal colors and for just two equal.
In the all-distinct case the first-order correction
vanishes, since at four colors their sum is zero
and the divided weights already agree there to first
order after the three pair factors are accounted for.
Thus the same cancellation holds after multiplying
by the product minus one. Equivalently, only the
all-equal and two-equal terms occur in the linear
coefficient of the bracket. Terms with just one
extra edge vanish by centering. An extra true triangle
also sees the even length \(uv\) with leading divided
weight one, so its fourth-vertex corrections in (3)
are unchanged.

Here are details on the four-element label itself.
For four active colors \(c_i\), write \(I(S)\) for
the indicator of a nonzero sum over \(S\). After
using all pair weights and the four triple corrections
the remaining factor for one label is \(X^L\), where
\(X=-e^h\) and
\[
 L=I(uvxy)-\sum_{|S|=3} I(S)+\sum_{|S|=2}I(S)-4 .
\]
This follows by inclusion and exclusion. The exponent
is zero when a color is inactive, using
\(-\sum_{|S|=1}I(S)\) for the last term. In degree
five one needs just the linear term for four active
colors. With \(q=4\), the exponent by multiplicity
pattern \(4,31,22,211\) is \(-8,-4,-4,0\).
All are even. Thus the constant correction vanishes
and the same calculation works for repeated labels.
The leading sign is \((-1)\) to the number of unequal
pairs other than \(uv\), since the four colors are
on the same side and \(uv\) has even length.
For \(L=-8\) three choices have positive sign. For
\(L=-4\) there are 18 positive and 24 negative.
Indeed among the 24 choices of pattern \(31\), half
have the singleton on \(uv\), giving positive sign.
Among the 18 of pattern \(22\), six agree on \(uv\),
giving positive sign. Thus the sum is
\(-8\cdot3-4(18-24)=0\).

In these first-order counts the specialization to
four colors is justified by \(q=4+O(h^2)\) and
[regularity of the character sums](jones-sparse-triangle.md#which-terms-survive).
Two distinct corrections on four active vertices
cost at least six orders. At four colors each
correction vanishes at constant order. The discrepancy
away from four colors gains two orders from \(q-4\).
This completes the check of (6).

## Excluding rank t plus one

Assume we are in case 1 with shared edges.
Let \(q_0\ge1\) count diamonds, and let
\(l=\sum_e\max(m_e-1,0)\), where \(m_e\) counts the
triangles through \(e\). Then \(l\le q_0\).
Let \(T\) be the union of triangle edges, with its
incident vertices. Write \(p\) for the number of
marks on \(T\), \(e_0\) for the number of edges
outside \(T\) with both ends marked, and \(z\)
for the number of triangle corners with a marked
neighbor in that triangle, counted per triangle.
Let \(B_i\) count triangles through \(i\), \(d_i\)
its marked neighbors, and \(L_0=\sum_i\min(B_i,d_i)\).

Use \(\mathcal D=c_5-6c_4\). Collect in \(R\)
the terms (4), the five-vertex table, (2) or (6)
when needed and the nonpositive long edge terms.
We claim
\[
 \mathcal D\le -66t-12z+24L_0-12e_0-
      \begin{cases}
          90q_0&p\le1,\\
          42q_0&p\ge2
      \end{cases}
      +R .                                                       \tag{7}
\]
Indeed use the
[interaction identity and triangle bound](jones-many-triangles.md#bounding-the-interactions).
The square at each vertex counts a pair of triangles
sharing an edge twice as two triangles meeting at
a vertex. Undo this by adding 48 per diamond.
The bound for one triangle subtracts 12 for each
of its edges with both ends marked. Undo any duplicate
subtractions, at most \(12l\) in all, and zero when
\(p\le1\). With \(W\) marks in the diamond,
(3) after the change of 48 gives at most
\(-102+12W\). This is at most \(-54\), or \(-90\)
when \(p\le1\). This proves (7).

The triangle cycles remain independent after insertion
of the extra path in case 1, since it is in no triangle.
Write \(a\) for the number of components of \(T\) and
\(t+\epsilon\) for its cycle rank, \(\epsilon=0,1\).
It has \(3t-l\) edges and \(2t-l+a-\epsilon\) vertices.
The [incidence proof](jones-many-triangles.md#how-many-corners-can-see-a-mark)
now gives
\[
       L_0\le 3t,\qquad
       L_0\le z+2t+l-p+\min(e_0,p).
\]
In detail, after contracting the components of \(T\)
the number of edges from marks to \(T\) outside \(T\)
is at most \(a+t-p-\epsilon\), counting a doubled
incidence just once. At most \(\min(e_0,p)\) are
doubled. On the inside use \(z\) for the first
unit at each vertex, then
\(\sum_{i\in T}(B_i-1)=t+l-a+\epsilon\).
For \(p\le1\), if \(W_0\) counts marked corners
with multiplicity, \(z=2W_0\), and there are at
most \(2W_0\) internal incidences. As
\(W_0\le t+l-a+\epsilon+p\), this gives
\(L_0\le 2t+l+W_0\).

Average the first two bounds for \(p\ge2\) and use
the last one for \(p\le1\). This proves
\[
 \mathcal D \le R-
    \begin{cases}
       18t+66q_0                     &p\le1,\\
       6t+12p+30q_0                  &p\ge2 .
    \end{cases}                                                  \tag{8}
\]
The subtracted amounts are at least 102 and 66
respectively. We check that they suffice for all
short holes.

### The short holes

If there is just one hole, a square gives at most
\(-84+36\cdot4=60\) from (4). A pentagon gives 30.
Larger holes cost nothing through degree five.
There is just one hole for the correction (2), a
pentagon. For \(a\ge3\) the long edge loss is at
least \((a+8\eta/3)Q_a\), enough to cover
\(6(a-1)+12\eta\) since \(Q_a=3(a^2-1)/4\).
For \(a=1\) we have \(k=1\) and can use
\(R\le30+6\eta\le30+6t\), strictly enough in (8).
For (6) the two edges of the square used by a missing
triple have positive lengths. Thus the \(-3\sum a_e\)
in (4) absorbs its six units. Only one common neighbor
is possible with a single hole.

It remains to consider the case where deleting a
degree-two vertex \(s\) with nonadjacent neighbors
\(u,v\) gives a connected chordal graph of 2-tree
blocks. Each hole is \(u,s,v\) and an induced
\(v,u\) path in that graph. Put \(c=|N(u)\cap N(v)|\)
**after** deletion. It is at most two.

* **Two common neighbors.** They are adjacent and
  separate \(u,v\). Indeed their edge and the two
  tips form a diamond, and a further path avoiding
  the two common neighbors would give a \(K_4\)
  minor in the chordal graph. Thus there are only
  two induced paths, both of length two. On the
  five vertices we have \(K_{2,3}\) with an edge
  between two leaves. The table gives \(-96\).
  Even allowing the full 12 in (6),
  \(R\le 2\cdot60-96+12=36\).
* **One common neighbor \(x\).** An induced path
  \(u,y,z,v\) requires \(x\) to see both \(y,z\)
  by chordality. There is at most one such path
  since the neighbors of \(x\) induce a forest
  (no holes and no triangles). In addition to
  the square there is therefore at most one
  induced pentagon. If present, each of the two
  edges \(ux,xv\) gives a square with an attached
  triangle, on distinct five-element sets including
  \(s\). Each gives \(-6\). The correction (6)
  is absorbed as before. Thus with \(W\) marks
  on the square, \(R\le-84+36W+30-12\) if the
  pentagon is present. For \(W\le3\) this is at
  most 42. For \(W=4\), \(t\ge4,\ p\ge3\), since
  \(u,v,x\) belong to triangles. The bound 78
  suffices by (8). Without the pentagon use 60.
* **No common neighbors.** Only induced paths of
  length three can matter. If any occur let \(A,B\)
  be their internal vertices next to \(u,v\),
  respectively. Each of \(A,B\) is a clique.
  For example two nonadjacent vertices of \(A\)
  have a shortest connecting path through
  \(B\cup\{v\}\), which would give a hole with
  \(u\). They each have size at most two, and
  there are at most three edges from \(A\) to \(B\)
  by absence of \(K_4\). Thus at most two pentagons
  cost at most 60 in all, unless there are three.
  In that last case both cliques have size two
  and just one cross edge is missing. There are
  four triangles on \(u,A,B,v\), with at least
  three distinct shared edges, the two clique
  edges and the central cross edge. Hence
  \(q_0\ge3\) and (8) covers 90.

This proves \(\mathcal D<0\) at the upper rank.
The [block argument](jones-two-tree-blocks.md)
proves the theorem and corollary at the lower rank.

## Checks

The [checker](../scripts/jones-partial-two-trees.py)
verifies the table by counting colorings of the
listed graphs and checks the four-element correction
against the original binary sum. It includes a
family of classical diagrams with arbitrarily many
triangles on one edge and tests the
[full polynomial recursion](jones-two-tree-blocks.md#summing-the-full-polynomial).
The [diagram command](../scripts/jones-sparse-cycles.py)
includes the elimination test and the coefficient
rules. [Lean](../Proofs/JonesPartialTwoTrees.lean)
checks the arithmetic bounds. The plane reductions,
the combinatorics of the color expansion and the
structural proof remain paper arguments.

~~~sh
python3 -S scripts/jones-partial-two-trees.py
python3 -S scripts/jones-sparse-cycles.py --self-test
~~~
