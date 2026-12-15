# Jones detection with a triangle basis and short induced cycles

**Theorem (paper).** Suppose every negative crossing of
a classical knot diagram interlaces exactly two crossings,
both positive. Form \(G\) on their distinct neighborhood
pairs, joining pairs when their members interlace. The
Jones polynomial detects the unknot under the following
conditions on \(G\).

1. The triangles are independent in the binary cycle space.
2. Every induced square has a common neighbor of all four
   vertices.
3. There is no induced pentagon.

The [chord height argument](jones-chord-heights.md) removes
conditions 2 and 3 when the triangles span the cycle space.

All tests are before cancellations. The other positive
crossings and the number of components of \(G\) are
unrestricted. The [fourteen-triangle corollary](jones-forest-neighborhoods.md)
also holds. Namely for connected interlacement and one
through fourteen triangles, some coefficient of
\(V(e^h)-1\) through degree five is nonzero. The same
[fifteen-triangle example](jones-triangle-tree.md#fifteen-triangles-suffice-for-cancellation)
has no induced cycle longer than a triangle.
With a wheel present and connected interlacement, the
[bound improves to thirty-six triangles](#how-many-triangles-are-needed-with-a-wheel).

This handles four-spoke wheels, including many in the
same block. For example start with a four-spoke wheel
and repeatedly glue in more along a single edge at
a time. Triangles remain independent since the two
sides have just one edge in common, which by itself
cannot support a nonempty cycle. Induced cycles lie
on one side since the ends of the gluing edge are
adjacent. The same proof allows gluing in individual
triangles, and joining the blocks by vertices and
bridges. A classical example is given below.

The main step is to grow a block by adjoining triangles,
allowing **all three vertices to be old**. The resulting
local estimates use a balance between additions sharing
just one old edge and additions with all three edges
already present. This extends the
[2-tree block argument](jones-two-tree-blocks.md)
beyond graphs obtainable by adding degree-two vertices.

## A more general test with counts

Use \(t,\rho\) for the triangle count and cycle rank.
One can apply the theorem separately on each connected
interlacement summand by the
[component and unit arguments](jones-sparse-negative.md#the-remaining-graphs).
Retain condition 1. In particular there is no \(K_4\),
whose four triangles sum to zero. Write \(s_j\) for
the number of induced cycles of length \(j\), and \(q\)
for the number of diamonds, that is, pairs of triangles
sharing an edge.

Let \(Y\) be the sum over five-element vertex sets in
the following table. Only 2-connected induced graphs
contribute. Put
\[
                       R_a=a s_4+Y .
\]

| Induced graph on five vertices | Contribution to \(Y\) |
|---|---:|
| Pentagon | 30 |
| Pentagon with one chord | −6 |
| Pentagon with two noncrossing chords | −18 |
| Pentagon with two crossing chords | −96 |
| \(K_{2,3}\) | −60 |
| \(K_{2,3}\) with its two centers joined | −36 |
| Wheel with four rim vertices | −192 |

On any summand already satisfying the
[forest neighborhood theorem](jones-forest-neighborhoods.md)
use that theorem. Otherwise \(q\ge1,\ t\ge2\).
The following tests **in place of conditions 2 and 3**
suffice on this summand.

* If \(\rho\ge t+2\) no further test is required.
* If \(\rho=t+1\) require \(R_{60}<48+6t+30q\).
* If \(\rho=t\) use the following test in **each**
  block \(Q\), with \(s\) triangles on \(n\) vertices.
  Set
  \[
       u=s-n+2,\qquad
       L(u)=13\lfloor u/2\rfloor+30(u\bmod 2).
  \]
  Require \(R_{96}(Q)\le L(u)\). We will see that
  \(u\) is the sum of the cycle ranks of the neighborhoods
  in this block. In particular it is nonnegative.

A block means a maximal 2-connected subgraph or a
bridge. Each square with a common neighbor gives a
wheel in the same block, and this wheel has just one
induced square. Thus conditions 2 and 3 imply all
these tests. In particular the tests allow any number
of wheels without counting one wheel against two rims.
At the lower rank we need the estimates separately
in each block for a determinant argument.

### The new entry in the table

Use the [calculation of the fourth and fifth coefficients](jones-partial-two-trees.md#terms-through-degree-five).
Through degree five this needs the triangle and diamond
terms, the induced squares, and the 2-connected
selections on five vertices in addition to the earlier
path, vertex and cut terms. The argument for these
contributions only used absence of \(K_4\) until
the enumeration on five vertices. On a five-set
with at least eight edges there is a vertex of
degree four. Its neighborhood has at least four
edges and no triangle, so it is a square. Thus
the wheel is the only new entry.

For the wheel, count spanning 2-connected selections
by their number of edges \(e\) and their number of
proper three-colorings \(C\). Their contribution per
selection is \(-(-2)^e C/32\).

| \(e\) | \(C\) | Number |
|---:|---:|---:|
| 5 | 30 | 4 |
| 6 | 18 | 12 |
| 6 | 30 | 2 |
| 7 | 6 | 4 |
| 7 | 12 | 4 |
| 8 | 6 | 1 |

Indeed the spanning pentagons use three rim edges
and two spokes. Each can take one further edge in
three ways. The other six-edge 2-connected selections
are complete bipartite, obtained by deleting opposite
rim edges. With seven edges delete a rim edge or a
spoke. For the full wheel choose the hub color then
alternate the other two. Thus the sum is \(-192\).
The [pentagon and common-neighbor formula](jones-partial-two-trees.md#two-connected-selections-on-five-vertices)
still works by assigning \(-18\) also to pentagons
with three chords, since the wheel gives four of
these and two nonadjacent pairs with three common
neighbors.

For \(\mathcal D=c_5-6c_4\), the part from each induced
square is
\[
                     -84-3\sum a_e+36\sum r_i ,                  \tag{1}
\]
where \(a_e\) is the edge length and \(r_i=x_i-1\)
is the vertex value. For
\(\mathcal E=c_5-\tfrac{19}3 c_4\) subtract another six.
Thus \(R_{60}\) bounds all induced squares and the
five-vertex table together for values zero and one.
Even with one exceptional value two, \(R_{96}\)
suffices. The sole possible negative edge, in an
overlap, is treated below.

## Reduction and the upper rank

Work on a connected interlacement summand still to
be considered. Assume \(c_2=c_3=0\). Throughout, use
the [reduction to pairs with labels](jones-partial-two-trees.md#reduction-to-the-color-calculation)
with the following changes.

* The [twin reduction](jones-pair-twins.md) through
  the classification of the seven-vertex component
  uses only \(\rho\ge t\), supplied by independence.
  It adds leaves or isolated vertices. The
  [count of links and exceptional values](jones-overlapping-pairs.md#there-is-only-one-overlap)
  gives
  \[
                 \rho-t+d+\sum_i r_i(r_i-1)/2\le1               \tag{2}
  \]
  with \(d\) the excess rank in the links between
  components. In particular \(\rho\ge t+2\) is
  excluded.
* The [small components and links](jones-pair-components.md)
  are replaced as before. In a support with just one
  missing pair \(uv\), all other vertices of the
  support form a clique of common neighbors, of size
  at most two by absence of \(K_4\). The common
  neighbors in the graph need no longer form a clique.
  We compute the additional correction below.
* All modifications involving just tree links attach
  trees or join components by paths or a star, without
  changing the old blocks. The
  [overlap substitution](jones-overlapping-pairs.md#replacing-the-overlapping-component)
  can also add a triangle along an existing edge
  \(ij\). This preserves independence and creates
  no induced squares or pentagons. Any new terms in
  the five-vertex table are nonpositive. If it
  enlarges a block, \(s,n\) both increase by one so
  the required bound on \(R_{96}\) still holds. The
  possible subtracted label is on \(ij\) alone.
  Here \(r_o=2\) is at the
  new tip, which lies on no induced square. Even if
  the length of \(ij\) is \(-1\), (1) is at most 63.

The final graph is connected. Use \(t,q\) for the
current counts, which only change in the case of
the new triangle at an overlap. At final rank \(t+1\)
there are \(t\) marks (values one), all other values
are zero, and no length is negative. Use the
[diamond estimate](jones-forest-neighborhoods.md#a-bound-in-terms-of-short-induced-cycles)
before dropping any negative entries of the table.
It uses only triangle independence and the coefficient
rules. Retain the length savings in (1), writing
\(H=3\sum_{\square}\sum_{e\subset\square} a_e\ge0\)
over induced squares. Thus
\[
           \mathcal D\le R_{60}-H+C-48-6t-30q,                  \tag{3}
\]
where \(C\) is any correction for nonclique labels.
The nonpositive long edge terms may still be used.

If the original rank was \(t+1\), (2) permits only
tree links, so \(C=0\) and the upper test proves
strict negativity. Otherwise the original rank
was \(t\) and one redundant link produced the upper
rank. We show that this too gives strict negativity.

### A link in a graph with a triangle basis

When triangles form a cycle basis they form one in
each block. In a block with at least three vertices
every edge is in a triangle, since every edge lies
on a cycle. The neighbors of a vertex within the
block induce a connected graph. Indeed take any two
incident edges. They belong to a common simple cycle
by 2-connectivity. In its expression as a sum of
triangles, those through the vertex give edges among
its neighbors with odd boundary exactly at the two
chosen neighbors. This proves connectivity.
Consequently all triangles of the block are connected
by steps sharing an edge. At a fixed vertex this
follows by walking in its neighborhood, and edges
of the block connect these walks. Thus in a block
of \(s\) triangles there are at least \(s-1\) diamonds.

More precisely, if \(m\) counts the block edges,
then \(m=n+s-1\). With \(m_e\) the number of triangles
on edge \(e\), we have for a block with triangles
\[
       \sum_e\binom{m_e}2 \ge \sum_e(m_e-1)
                           =3s-m=s-1+u .
\]
The sum of neighborhood ranks in this block is
\(3s-2m+n=u\) by connectivity of the neighborhoods.
For a bridge \(u=0\). Since \(L(u)\le30u\), the
additional \(u\) diamonds cover \(R_{60}(Q)\)
whenever the block meets the lower rank test.

In the case of a redundant link remove the interior
of a path on the cycle of links. The path has length
two with nonadjacent endpoints, or length three.
The rest is a connected graph with a triangle basis
whose blocks meet the lower rank test. Write
\(R_{\rm new}\) for the part of \(R_{60}\) involving
at least one of the removed vertices. We may use
\(R_{\rm new}\) in place of \(R_{60}\) in (3) if
we replace \(q\) there by
\(\sum_{Q:\,s\ge1}(s-1)\), by the preceding count.
This sum is at least one since we started with
shared edges, and we may still retain all the length
savings. For the
[case of two missing edges](jones-pair-components.md#two-missing-edges)
we choose one of the two new paths. There is only
one new hole, the pentagon running along both paths
and the present edge. The correction is
\(3k(a-1)+6k\eta\) where \(a\) is the present
edge length, \(\eta\) its triangle count, and \(k\)
the number of copies of the triple. The
[long edge estimate](jones-partial-two-trees.md#the-short-holes)
absorbs it at \(a\ge3\), and at \(a=1\) it is at
most \(6t\). Hence (3) suffices. Three missing
edges give the star at lower rank.

Otherwise let \(u,v\) be the ends of the removed path.
Write \(c\) for the number of common neighbors of
\(u,v\) in the rest of the graph, and \(P\) for the
number of induced paths of length three between them.

**One missing pair.** If the new path is \(u,p,v\),
each of its \(c\) squares contributes at most 60, and
the \(P\) new induced pentagons at most 30 apiece.
For each two common neighbors \(x,y\), the graph on
\(u,v,p,x,y\) contributes \(-96\) if they are adjacent,
\(-60\) otherwise. A support containing \(u,v\)
has size two, three or four. Write \(k_x\) for the
number containing \(u,v,x\), at most two. The
correction is
\[
 C=6|\{x:k_x>0\}|+
        6\sum_x k_x|\{y\ne x:y\in N(u)\cap N(v),\quad
                                              y\not\sim x\}| .  \tag{4}
\]

Indeed use the [four-set calculation](jones-partial-two-trees.md#restoring-a-missing-pair-inside-a-component).
The proof on the support itself applies unchanged,
including the vanishing of the four-color contribution
and the correction six per distinct missing triple.
The one additional interaction comes from a common
neighbor \(y\) not adjacent to \(x\). It supplies
the two centered edges to the **missing** side of
\(uvx\). Their multiplier after summation at \(y\)
is \(-2h(1+{\bf1}_{u=v})\) at first order, with
equality here denoting agreement of colors. In the
[correction bracket](jones-triangle-tree.md#restoring-the-triple-with-a-missing-edge)
the first order vanishes in total, but on agreement
on the missing side it is \(4k_x+4k_x\), from all
equal and just that pair equal. Thus the extra term
is \((-3/8)(-2)8k_x=6k_x\). A common neighbor adjacent
to \(x\) sees all three and gives zero by the
four-set calculation. This proves (4).

The first part of (4) is covered by the length terms
of (1), since \(ux,xv\) then have positive lengths.
The second part costs at most 24 for each nonadjacent
pair of common neighbors. We therefore have
\[
           R_{\rm new}-H+C\le 60c-36\binom c2+30P\le84+30P .          \tag{5}
\]
If \(P=0\), use \(48+6t+30\ge90\).

When \(u,v\) are in one block with \(s\) triangles
and \(P>0\), count the cycle rank on the union of
the endpoints and their neighbors **in that block**.
Take all spokes from the endpoints and the \(P\)
edges between their exclusive neighbor sets. These
edges are distinct, and the rank so far is \(c+P-1\).
If \(c=0\), connectivity of each neighborhood adds
at least two further edges in total, since each
endpoint has degree at least two in the block.
If \(c>0\), each exclusive side has a vertex and
needs an edge toward the common part, again at
least two further edges. Thus \(s\ge c+P+1\),
with at least \(s-1\) in the replacement for \(q\).
If \(c=0\), use \(30P\) in (5), and otherwise
use \(84+30P\). Both are
strictly below \(48+6s+30(s-1)\).

In different blocks, take the fixed route through
the block tree between \(u,v\). A distance of two
gives only one path of length two and no induced
path of length three, since each traversed block
has adjacent terminals. For distance three there
are either three adjacent steps, giving one path,
or an edge and a traversal of distance two in a
block. The latter block has \(s\ge2\) since
its terminals are nonadjacent. Here \(2P\le s+2\).
Indeed if one terminal has degree \(d'\) in the
block, take its star, a tree spanning its neighborhood,
and the edges from the other terminal to their \(P\)
common neighbors. The rank is \(d'+P-2\ge 2P-2\).
Thus \(30P\) is again below
\(48+6s+30(s-1)\). Larger distances give no new
short holes.

**A path of length three.** There is no correction.
For adjacent endpoints only the new square is
induced. Otherwise only the \(c\) pentagons can
matter, and either \(c\le1\) or all two-edge paths
are in a single block with \(s\ge2\) and \(2c\le s+2\).
The same bounds suffice. This settles the upper rank.

## The lower rank and adding triangles

Assume the final rank is \(t\). Work within a block
\(Q\) of \(s\) triangles. We will recover all the
bounds used in the [2-tree proof](jones-two-tree-blocks.md).
Here are the changes in the argument. Each induced
square and each 2-connected selection on five vertices
lies inside one block. By the test on \(R_{96}\)
their combined contribution is at most \(L(u)\).
We set this aside until the reuse steps have
been counted.

Use the same vertex charges with
\[
             h_i(Q)=B_i(Q)-\sum_{j:\,ij\in Q}r_j ,
\]
where \(B_i(Q)\) counts triangles at \(i\) in \(Q\).
In a block with edges the neighborhood at \(i\) is
connected, hence
\[
             B_i(Q)\ge \deg_Q(i)-1 .                             \tag{6}
\]
This is also true at a bridge. In particular with
ordinary values zero and one we have \(h_i\ge-1\).
A neighbor of the exceptional value two can have
\(h_i=-2\). The interaction between blocks is still
accounted for by adding \(12\sum h_i(Q)^2\) inside
each and subtracting the square of the sum times
twelve at each vertex. The
[edge and triangle formulas (3) and (4)](jones-two-tree-blocks.md#local-contributions)
apply, with a subtraction of one edge term on
**each reuse** of an edge. Their derivation by
expanding the squares involves the actual \(B_i\)
and degrees and remains valid with (6).

### Order of addition

Use the same root as in the 2-tree argument.
Start with a triangle through the parent vertex
of the block, then process all triangles through
that vertex. In its connected neighborhood start
at the corresponding edge, grow a spanning tree,
then take the remaining edges. Each tree step
introduces a new vertex. Each remaining edge gives
a triangle that reuses the two spokes at the parent
and adds its third edge. In a block with the signed
overlap root \(o\) in its sole triangle \(oij\),
next process all triangles through \(ij\). They
have distinct new tips. This handles every triangle
of negative effective length before any further step.

Complete the list by adding a triangle sharing at
least one edge at a time, possible by connectivity
through shared edges. A step introduces either one
new vertex or none. Call the latter a reuse step
of type \(l\) when the triangle has \(l\) edges
already present, \(l=1,2,3\). All edges are covered.
If \(n_l\) counts reuse steps of each type, then
\[
                              n_1=n_3 .                          \tag{7}
\]
Indeed, after the first triangle a new vertex adds
one to the cycle rank, while a reuse step adds
\(3-l\). The final rank is \(s\). The intermediate
graph need only contain the edges introduced so far.
Take all lengths and vertex values from the final
graph.

The initial triangle and steps introducing a new
vertex have exactly the bounds in the 2-tree proof.
To check that the estimates also work at intermediate
values of \(h\), in the root estimate for \(\mathcal E\)
extend its [relaxed charge \(G_r\)](jones-two-tree-blocks.md#the-e-bound-at-an-arbitrary-value-two)
constantly below \(-2\). The same one-step bounds
hold, and the extension disappears at the end by (6).
When \(\mathcal E\) is used, allow 24 per triangle
and subtract 24 at every new marked child, including
the two children of the initial triangle when marked.
In \(\mathcal D\) only the marked-child subtraction
is made.

### Bounds for a reuse step

Here is the local calculation. Write \(i,j,k\) for
the three vertex values. Name the old edges, in
order, \(ij,ik,jk\), taking the first \(l\) of them.
At each corner of value \(r\) put
\[
             u_r=1-\sum_{\text{new edges there}}
                                      r_{\text{other end}},
\]
using positions for repeated values. This is the
increment of \(h\). For all-ordinary triangles
\(u_r\in\{-1,0,1\}\). Write
\[
 \begin{split}
 D_r(u)&=
   \begin{cases}
     12|u|&r=0,\\
     -3u&r=1,
   \end{cases}\\
 F_r(u)&=(24+7r)\max(u,0)+(12-9r)\max(-u,0) .
 \end{split}
\]
At an ordinary vertex the increment of the charge
in \(\mathcal D\) is at most \(D_r(u)\), whether
this block is the parent or a child there. For
\(\mathcal E\) away from a root block use \(D_r(u)\)
as well, allowing another 24 once in total. Indeed
the child block charge at its parent on positive
values has slopes 36 and 16, and on negative values
the charge per unit of magnitude is 12 or 3. This
increases the bound by at most 24 for the one
possible parent. In a root block use \(F_r(u)\)
at each ordinary vertex. This follows by differencing
\(-G_r\) at consecutive integers in both directions.

Let \(T,E\) be the triangle and edge expressions
with the local squares included, as in
[formula (3)](jones-two-tree-blocks.md#local-contributions).
Let \(w=i+j+k\). Start at \(T(i,j,k)\), subtract
\(E\) on each old edge, and add the increments just
given. For each old edge use the diamond term with
one prior triangle there. The others have nonpositive
contribution. In addition use the following rules.

* In ordinary \(\mathcal D\) add \(-102+12(w+1)\)
  per old edge. This uses at most one at the fourth
  corner, and applies also with root \(-1\). If the
  triangle includes that root, it has \(i=-1,\ l=2\)
  by the chosen order. Use zero increment there as
  its square is handled globally.
* In the overlap case the new triangle in a reuse
  step is ordinary with positive effective length.
  A previous triangle may have negative length.
  Use \(-84+12(w+2)\) per old edge.
* For ordinary \(\mathcal E\) add 24 for the triangle
  and \(-104+12(w+1)\) per old edge, in addition to
  the possible 24 for the parent.
* For root blocks in \(\mathcal E\) add 24 for the
  triangle and \(-104+12(w+2)\) per old edge. If
  the triangle includes the root we have \(i=2,\ l=2\)
  and use \(-28\) for its increment there.

The following upper bounds result by substituting the
eight triples of ordinary bits and the four pairs for
the two rows with a prescribed exceptional vertex.

| Estimate | One old edge | Two old edges | Three old edges |
|---|---:|---:|---:|
| \(\mathcal D\), ordinary values | −57 | −129 | −201 |
| \(\mathcal D\), includes \(-1\) | — | −162 | — |
| \(\mathcal D\), overlap | −27 | −69 | −111 |
| \(\mathcal E\), ordinary block | −13 | −91 | −169 |
| \(\mathcal E\), root block, ordinary values | 6 | −57 | −55 |
| \(\mathcal E\), includes 2 | — | −48 | — |

For example in a root block in \(\mathcal E\), one
old edge gives the expression
\[
 \begin{split}
 T_E(i,j,k)-E_E(i,j)+24-104+12(w+2)\\
       {}+F_i(1-k)+F_j(1-k)+F_k(1-i-j).
 \end{split}
\]
At \(i=j=1,k=0\) the last three terms sum to 74,
giving six overall. By (7) each such step can be
paired with one costing at least 55, for a combined
bound \(-49\).

Thus in ordinary \(\mathcal E\) we still have at
most \(-44\) per extra triangle on average, since
\(-13-169\le-88\). In root blocks we still have
at most \(-18\) per extra triangle. In \(\mathcal D\)
the bounds suffice individually, using \(-33\)
per ordinary triangle beyond the first and \(-24\)
in the overlap case.

### Keeping the savings

Relative to the bounds just stated, each type-two
step saves at least 30 and each pair of types one
and three saves at least 13. For example in root
blocks for \(\mathcal E\) those differences are
\(48-18\) and \(49-36\). The other rows give at
least as much. Since an initial triangle and all
the new-vertex steps account for \(n-2\) triangles,
\[
                 u=n_1+n_2+n_3=2n_3+n_2 .
\]
Consequently the saving is at least
\(13n_3+30n_2\ge L(u)\). This absorbs all the
terms set aside from the table and (1), within
the same block. It is also possible to keep the
net saving, as we do below for \(\mathcal E\).

## Completion at the lower rank

We spell out the remaining points needed to carry
over the proof.

* At \(r_o=-1\), every root block starts with a
  bridge or triangle and its \(h_o\) can only
  increase. The [saving of 24](jones-two-tree-blocks.md#root-at-the-value-minus-one)
  at an unmarked child of an initial triangle with
  two unmarked children holds in the final block.
  Indeed this child has a neighbor of value \(-1\)
  and another of value zero, so (6) gives \(h\ge2\).
  The saving is used only without a negative child
  block at that vertex. As before a negative child
  block needs a mark by (6). Thus both estimates on
  the number of exceptions hold. The remaining
  triangles cost at least 33 apiece, as needed
  there. This gives \(\mathcal D<0\).
* For the seven-vertex component only ordinary
  blocks occur. For an overlap, any signed lengths
  are accounted for on the first new tips and in
  the overlap row of the table. The root still has
  either at most three bridges, or one triangle
  with at most one further bridge to a mark.
  The [two root bounds](jones-two-tree-blocks.md#the-seven-crossings-at-one-vertex)
  therefore give \(\mathcal D<0\) in these cases.
* At \(r_o=2\) without the overlap, let \(f\) count
  triangles beyond the first in each block having
  triangles. For \(\mathcal E\) we have the estimate
  \[
   \mathcal E\le 8t-82-26f+
            \sum_Q\big(R_{90}(Q)-L(u_Q)\big).                   \tag{8}
  \]
  Indeed the initial triangle gives at most eight
  and additional ones at most \(-18\) on average
  in each block, with the extra saving just proved.
  The square bound for \(\mathcal E\) uses 90 in
  place of 96 by (1), so every summand is nonpositive.
  When the original graph fails
  the forest test we have \(f\ge3\), since a cycle
  in a neighborhood gives at least four triangles
  in one block. The bound is strictly negative
  through \(t=19\) in this case. In particular this
  proves the stated coefficient corollary.

Finally suppose \(|V(-1)|=1\) in the last case.
Use the [determinant cut for larger blocks](jones-two-tree-blocks.md#the-determinant-cut-for-larger-blocks).
The cut integrality proof uses only the bipartition
and the fact that labels stay in one block, which
holds since supports are now cliques. At each
nonroot vertex its parent value is at least \(-1\)
unless it is adjacent to \(o\), when it is at least
\(-2\). For any child block \(Q\) with \(s\ge2\)
triangles we have \(h_i(Q)\le s\) and
\[
                 8-44(s-1)\le\min(-36,-16h_i(Q)).
\]
These are precisely the inputs for the induction
below a large block. A large root block including
descendants gives at most \(8-18(s-1)\le-10\)
since we used the relaxed charge, leaving twelve
available at each unmarked child with incoming
value \(-2\). This covers the possible eight from
that subtree. All single triangles and bridges use
the original bounds. Hence
\(\mathcal E\le-66\) as in the determinant proof,
finishing detection.

In particular, for a connected interlacement graph
failing the forest test but meeting the more general
tests with counts,
the first five coefficients suffice through **nineteen**
triangles. In the case where the overlap adds a
triangle, the strict bound for \(\mathcal D\) is
independent of the count.

## How many triangles are needed with a wheel?

Under conditions 1–3 of the theorem, with connected
interlacement and at least one wheel, **vanishing
through degree five requires at least 37 triangles**.
More precisely let \(W\) be the number of induced
four-spoke wheels. With such vanishing we must be
in (8), and
\[
              8t\ge82+26f+102W+\sum_Q L(u_Q).                   \tag{9}
\]
Indeed \(s_4\le W\) and \(Y\le-192W\) because
there are no induced pentagons. Hence \(R_{90}\)
is at most \(-102W\). All the counts on the right
of (9) may be taken on the original graph since
only tree links were added in this case.

By the [two endpoint orders](jones-forest-neighborhoods.md)
each induced cycle in a neighborhood is a square
under independence of triangles. The argument applies
after restricting the two orders to the vertices
of that cycle. Every cycle is a binary sum of induced
cycles by splitting along chords. Thus \(W\ge1\)
and if \(W=1\) there is exactly one unit of cycle
rank in all the neighborhoods together. Indeed each
such square identifies its wheel and its unique hub.
Neighborhood ranks add across blocks, so in this
case \(\sum_Q L(u_Q)=30\).
Together with \(f\ge3\), (9) gives
\(8t\ge82+78+102+30=292\). For \(W\ge2\) even
\(82+78+204\) suffices. This proves the claimed
bound. No sharpness is asserted for diagrams with
a wheel.

## Example and checks

Use the word
\[
                z\,4\,0\,z\,2\,1\,3\,w\,4\,2\,w\,0\,3\,1 .
\]
Keep the letters positive. Apply the
[pair replacement](jones-sparse-cycles.md#examples-in-every-order-from-four-on)
on the numbers with internal bits zero and negative
multiplicities \((3,4,5,4,4)\), starting at zero.
The graph on pairs is a wheel with hub 4 and rim
\(0,1,2,3\) in order. The extra labels are on
\(04,24\). For the [plane test](jones-sparse-negative.md#sharpness-and-verification)
give the pairs \(0,2,4\) bit zero and the others
bit one. The negatives take bits opposite their
pairs, and \(z,w\) both take bit one. This gives a
32-crossing classical example with
\[
                   V(e^h)=1+102h^4-54h^5+O(h^6).
\]
Replacing \(z\) by three names in opposite orders
at the two visits and increasing lengths at \(0,4\)
by two gives \(1+120h^4-132h^5+O(h^6)\).

The [checker](../scripts/jones-wheel-blocks.py)
compares both with the full binary sum. It also
checks the new five-vertex count, the missing-pair
corrections and the cut divisors. The
[diagram command](../scripts/jones-sparse-cycles.py)
tests triangle independence and computes the required
block counts. If the determinant is needed for a
large block beyond partial 2-trees, it reports an
explicit divisor and a lower bound on the order.
[Lean](../Proofs/JonesWheelBlocks.lean) checks the
arithmetic of the reuse steps and the short path
bounds. The graph arguments and application to the
Jones polynomial remain paper proofs.

~~~sh
python3 -S scripts/jones-wheel-blocks.py
python3 -S scripts/jones-sparse-cycles.py --self-test
~~~
