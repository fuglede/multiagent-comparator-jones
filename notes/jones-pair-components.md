# Joining components of the graph on pairs

**Theorem (paper).** Let every negative crossing of a
classical knot diagram interlace exactly two crossings,
both positive. Form \(G\) on their distinct neighborhoods
\(H_i\), joining two pairs when their members interlace.
Let \(J\) be the interlacement graph on the positive
crossings outside these pairs. Suppose

1. no two triangles of \(G\) share an edge,
2. each component of \(J\) has at most four vertices,
3. each vertex of \(J\) with a neighbor in \(J\) meets
   at most one pair.

Then the Jones polynomial detects the unknot in this
class. The graph \(G\) may be disconnected.
**If \(J\) has no edges, the only restriction on the
graph on pairs is condition 1.** There is no bound on
the number of pairs an isolated vertex of \(J\) can meet.
The [overlap theorem](jones-overlapping-pairs.md)
removes condition 3 altogether.

The [determinant proof](jones-triangle-determinant.md)
settles the connected case when each component of \(J\)
with edges meets just one pair. Two additions here are
a path of length three in place of a square of \(J\),
and a count of the possible supports of labels joining
different components. The count leaves only one new
local Taylor correction.

## Erasures and pairs without negatives

Use the [erasures and connected summands](jones-sparse-negative.md#the-remaining-graphs).
An erasure of opposite-sign equal rows removes a
negative with neighborhood \(H_i\) and an isolated
vertex of \(J\) with the same neighborhood. If the
last negative at \(H_i\) disappears, the two freed
members become outside positives. In particular
condition 2 need not survive a fresh choice of pairs.

To avoid this problem **retain every original pair**.
Use signed length \(b_i\) equal to the negative count
minus the number of isolated outside positives whose
only neighbors are \(H_i\). Do the counting
before erasure and absorb each of those positive
crossings into the signed length, using its identical
label. This keeps \(x_i=(2\deg(i)+l_i+\chi_i-b_i)/2\)
unchanged as \(l_i\) decreases by one per absorption.
The counts of \(v_2,v_3\) are the original counts,
and such outside vertices contribute nothing to the
nonedge and variation terms.

We work on each original connected interlacement
component with a triangle. This avoids any need to
recheck the hypotheses after erasure. For a component
without triangles the [triangle-free theorem](jones-sparse-cycles.md)
already works before erasure. Jones one implies Jones
one for each component by multiplicativity and the
normalization. A connected component without negative
crossings is handled by positivity. Thus it suffices to
exclude Jones one on the components with triangles.
Use \(t\ge1\) for the number of triangles of \(G\)
on one such component and assume \(c_2=c_3=0\) in
\(V(e^h)=1+\sum_{j\ge2} c_j h^j\).

Every component of \(J\) with edges is a triangle or
square by balance and size. For each incident \(H_i\),
let \(T_i\) consist of the vertices of the component
meeting \(H_i\). A vertex outside \(T_i\) sees evenly
many members of \(T_i\) by even common neighbor counts
with a member of \(H_i\). Thus in a triangle
\(|T_i|\ge2\), and in a square the possibilities
are two opposite vertices, three vertices or all four.
As in the [leaf construction](jones-sparse-triangle.md#only-one-component-can-have-an-edge)
the full square is impossible.

The nonempty \(T_i\)'s are disjoint by condition 3.
If there is just one, use the [extra leaf](jones-sparse-triangle.md#a-new-leaf-in-the-binary-calculation)
with \(x_p=2\). If two, the component is a square
and the two opposite pairs are its two \(T_i,T_j\).
Use these as \(H_p,H_q\) and insert a path
\(i,p,q,j\) in \(G\). Both new vertices have
\(\chi=0,\ b=0,\ x=2\). No triangle has been added,
and the old \(x\)'s have not changed.

The [two counts](jones-sparse-triangle.md#interlacing-positives-outside-the-pairs)
now read
\[
           \sum_i x_i=m,\qquad
           \sum_i x_i(x_i-1)+N=2t.                              \tag{1}
\]
Here \(m=|E(G)|\) after the additions, and \(N\) counts
the nonedges in the supports \(S_z\) of the remaining
outside positives with multiplicity. Indeed a square
seen by two pairs had \(v_2=1,\ v_3=4\), and variation
four for each attachment from the four cut edges.
The path adds four to the sum of the \(x\)'s and three
to \(m\), replacing its \(v_2\). It adds eight to twice
the sum of \(x_i(x_i-1)\), replacing the variations.
The other attachments are checked in the
[proof for a single leaf](jones-triangle-tree.md#checking-1-with-the-added-leaves).

## Why the enlarged color sum is valid

We can use [the pair formula](jones-sparse-cycles.md#summing-out-one-coordinate-per-pair)
even if there is no crossing with label \(\beta_p\).
For a vertex use a coordinate pair \(\alpha_i,\beta_i\)
and use the nondegenerate pairing on labels with matrix
\[
                        \begin{pmatrix}G&I\\I&0\end{pmatrix}.
\]
The two pair labels are \(\alpha_i,\alpha_i+\chi_i\beta_i\),
the signed length has label \(\beta_i\), and each remaining
outside label is \(\sum_{i\in S_z}\beta_i\). All pairings
on the actual crossings agree with interlacement, also
on the new path. For example its two pairs have repeated
\(\alpha_p,\alpha_q\) labels, with their four mutual
pairings one.

In general a nondegenerate alternating realization of
the crossing pairings can use extra dimensions. To see
this, let \(W\) be the span of the actual labels and
\(R\) its radical for the pairing. In any realization
\(W/R\) is the same space with the same labels, since
a combination is in the radical exactly when the same
combination of interlacement rows is zero. Split off a
nondegenerate complement to \(R\) in \(W\), then complete
a basis of \(R\) to hyperbolic pairs orthogonal to this
complement. The partners are unused by the labels.
In the [binary formula](jones-seifert-flow.md#the-formula)
the form on coordinate values is the inverse pairing
plus all label outer products. In a term with selected
zero tests the partners remain free and still pair to
the radical coordinates by the identity. More precisely,
if \(s=\dim R\) and the projection of the constraint
space to the radical coordinates has dimension \(u\),
these \(s\) free partners and \(u\) directions raise
the dimension by \(s+u\) over the restriction where
all these coordinates are zero. They raise the alternating
rank by \(2u\), by elimination against the free partners.
Thus dimension minus half rank increases by \(s\),
exactly cancelled by the increase in the normalization.
Extra unused hyperbolic pairs cancel in the same way.
This proves invariance under the enlargement.

For the [color interpretation](jones-sparse-cycles.md#summing-out-one-coordinate-per-pair)
we also check bipartiteness explicitly. Put
\(\sigma_i=\delta_{u_i}+\chi_i\) modulo two using the
[checkerboard bits](jones-two-negative-minimum.md#planarity-rules-out-the-longer-cycles)
at a member \(u_i\in H_i\). The two members have
the same bit, by comparison at one original negative.
For a new leaf or a new vertex on a path they have the
same bit by the internal triangle or square. At a
remaining outside positive \(z\), the common neighbor
count with \(u_i\) has parity \(\chi_i\) for \(i\in S_z\).
Consequently all \(\sigma_i\) on \(S_z\) agree.
For every edge of the enlarged graph,
\[
                 \sigma_i+\sigma_j=1+a_{ij}\pmod2,
\]
by counting the common neighbors of \(u_i,u_j\).
Here \(a_{ij}\) counts supports using both ends.
The diagonal of the inverse pairing plus outer products
vanishes by degree parity. Its edges are
\(\alpha_i\beta_i\) for \(\chi_i=0\) and the
\(\beta_i\beta_j\) with entry
\({\bf1}_{ij\in E(G)}+a_{ij}\). On a nonedge the
count \(a_{ij}\) is even by the same plane test.
Put \(\beta_i\) on side \(\sigma_i\) and \(\alpha_i\)
on the opposite side for \(\chi_i=0\), the same side
otherwise. This gives exactly the bipartition required
by the color sum. In particular every positive edge
length is odd.

## The graph of joins

Let \(n=|V(G)|\), let \(g\) be the number of components
of the enlarged \(G\), and let \(\rho=m-n+g\).
On these components form a multigraph \(D\) with
\(a_{ij}/2\) edges for every **nonedge** \(ij\) of
\(G\), allowing loops and parallel edges. It is
connected, because every support crossing between
components contributes all the corresponding links.
Its cycle rank is \(d=N/2-g+1\). With \(r_i=x_i-1\),
(1) gives
\[
           (\rho-t)+d+\sum_i r_i(r_i-1)/2=1 .                    \tag{2}
\]
Every term is nonnegative, the first by independence
of the triangles in the binary cycle space.

We need only analyze supports \(S_z\) containing a
nonedge. If such a support meets \(h\) components
with sizes there \(n_1,\ldots,n_h\), then
\[
                   \sum_{i<j} n_i n_j\le h.                      \tag{3}
\]
Indeed each cross pair requires a distinct edge in a
subgraph of \(D\) on \(h\) vertices, and that subgraph
has cycle rank at most one. Internal missing edges
would use additional loops. Thus supports of size
greater than two with a missing edge are as follows.

* Within one component there is a single missing edge,
  accounting for the unique loop. Now \(d=1\), so
  \(\rho=t\), and the only simple cycles of \(G\)
  are triangles. Two distinct common neighbors of that
  missing pair would give a square. Thus the support
  has size three.
* Across two components the sizes are one and two.
  The two vertices in the second are adjacent, and
  the two missing edges give the unique parallel pair
  in \(D\).
* Across three components there is one vertex in each,
  giving the unique cycle of \(D\), a triangle.

In particular if any such support occurs, every
nonclique support of size greater than two is the
**same triple**, since each uses up the unique cycle
of \(D\) and its edges specify the missing pairs.
For a loop, use also the uniqueness of the common
neighbor. Each missing pair in this triple occurs
exactly twice in all, so the multiplicity \(k\)
of the triple is one or two. All cliques have size
at most three by edge disjointness.

## Replacing the links

A missing pair used twice as a two-element support
can be replaced by a path of length two between its
endpoints, with zero lengths on the new edges and
\(x=2\) at the new vertex. This is the
[exact character sum](jones-triangle-tree.md#replacing-the-missing-edge).
No triangles are created. It preserves (1) with
\(N\) reduced by two. Make all such replacements.

If no nonclique triple occurs, the graph is now
connected and the upper and lower rank proofs apply.
For precision, the enlarged graph has rank \(\rho+d\).
For \(t+1\) use the [upper rank calculation](jones-many-triangles.md).
For \(t\), (1) leaves a zero or three among the \(x_i\),
and we use the [rooted proof](jones-triangle-tree.md#rooting-at-the-zero-of-x)
and the [determinant cut](jones-triangle-determinant.md#the-remaining-problem).
All these arguments from the color sum on require only
(1), the bipartition and the stated graph conditions.
They allow arbitrary signed lengths on the formal pairs.
If just one edge of a triple is missing,
the [square correction](jones-triangle-tree.md#restoring-the-triple-with-a-missing-edge)
applies unchanged after the remaining tree links are
inserted.

### Three missing edges

Suppose \(S_z=\{u,v,w\}\) has all three edges missing.
If \(k=1\), the second occurrence of each missing edge
is a two-element support, so on the three coordinates
\(\beta_u,\beta_v,\beta_w\) all three pair sums and
their triple sum occur. This is impossible by the
[checkerboard signing](jones-checkerboard-lift.md#construction-from-the-crossing-word).
Indeed these three coordinates come from actual original
negative crossings, since a support crossing components
cannot use a newly added leaf or path vertex. They extend
to a crossing basis. All four sums occur on the same
side of the bipartition. Give the triple column three
positive signs by row switches. Its two-row minors
with each pair column force equal signs on that pair,
so the three pair columns have determinant of magnitude
two. This contradicts the minor bound of one.

For \(k=2\) replace the two copies of the triple by
a star on \(u,v,w\) with new center \(p\), all edge
lengths zero and \(x_p=3\). Summing at \(p\) against
the character of the three colors' sum gives one
when it vanishes, \(X^2\) otherwise. This is exactly
the weight of the two triple labels, with endpoint
powers unchanged since two incidences become one edge
at each vertex. The center goes on the opposite side
from the three endpoints. This time \(m\) increases
by three and \(N\) drops by six, again preserving (1).
The star joins three different components, so the
result has rank \(t\) and no missing pairs. The
determinant proof applies.

## Two missing edges

Let the triple be \(u,v,w\) with just \(vw\) present,
of length \(a\), positive odd. Let
\(\eta={\bf1}_{vw\text{ belongs to a triangle of }G}\).
Temporarily use the three divided pair weights for each
triple, leaving the \(x_i\)'s fixed, and insert a
two-edge path for each missing pair as above. The
resulting graph has rank \(t+1\), no new triangles
and a pentagon \(u,p,v,w,p',u\). This is its shortest
nontriangle cycle since the two inserted paths are
both necessary to follow the unique cycle of \(D\).
In particular both new vertices \(p,p'\) are marked
and lie outside all triangles. There are exactly \(t\)
marks, so \(t\ge2\).

Restoring the \(k\) triples changes the coefficients by
\[
             (\Delta c_4,\Delta c_5)
                       =(0,3k(a-1)+6k\eta).                      \tag{4}
\]
To see this use [the correction formula](jones-sparse-triangle.md#restoring-three-element-sets)
before inserting the two paths. The two missing pairs
of length two carry just their divided weights. For
\(A=a+4\) the correction on the three vertices alone
is
\[
\begin{split}
 \frac{P^3ZX^{-4}}{(q-1)^2}\big[&
    X^{-2A}(X^{4k}-1)\\
    &+(q-2)(X^{-A-a}+2X^{-A-2})(X^{2k}-1)\\
    &+(q-2)(q-4)X^{-A}(X^k-1)\big],
\end{split}
\]
with \(X=-e^h,\ Z=H+BX^2,\ P=BX^2/Z\).
The prefactor starts with \(-3h^3/8\). The first order
of the bracket cancels and the second is
\(4k^2-8ak+4(k\bmod2)\), giving \(3k(a-1)\) since
\(k=1,2\). The vertex insertions on these three active
colors have no effect because of the first-order
cancellation.

As in the [one-missing-edge proof](jones-triangle-tree.md#restoring-the-triple-with-a-missing-edge),
a second correction costs at least six orders and an
extra vertex with just one centered edge integrates to
zero. An extra vertex with two edges is possible only
on the side \(vw\), when \(\eta=1\). At leading order
the sum over that vertex multiplies the active terms by
\[
                         -2h(1+{\bf1}_{y_v=y_w}).
\]
Indeed each admissible color contributes
\((-h/2)(-2)^2\) by [the three-color rule](jones-many-triangles.md#other-cycles-and-their-intersections),
and the number available is two on agreement and one
otherwise. The unrestricted first order cancels as above.
Restricted to agreement it is \(4k+4k=8k\), for all
equal and just \(v,w\) equal. This gives
\((-3/8)(-2)8k=6k\), proving (4).

If \(a\ge3\), then \(3k(a-1)+6k\eta\le6(a+1)\).
The contribution of the long edge to \(c_5-6c_4\)
is at most \(-(a+8\eta/3)Q_a\), with \(Q_a=3(a^2-1)/4\).
This absorbs (4). Indeed \(aQ_a\ge6(a+1)\) for
\(a\ge5\), and at \(a=3\) the correction is at most
12 without the triangle and 24 with it.

For \(a=1\) we have \(k=1\), leaving at most six extra
units. The [upper rank estimates](jones-many-triangles.md#how-many-corners-can-see-a-mark)
give, with \(p_0\) the number of marks lying in triangles,
\[
 c_5-6c_4\le
 \begin{cases}
 -18t+36 & p_0\le1,\\
 -6t-12p_0+36 & p_0\ge2 .
 \end{cases}
\]
Both are strictly negative for \(t\ge3\).
For \(t=2\) the only marks are \(p,p'\). The six units
are needed only for \(\eta=1\). In that case the
quantity \(L_0\) in (7) of the upper rank proof is
at most three. The two marks have only \(u,v,w\)
as neighbors, each of \(v,w\) sees one mark and
\(u\) belongs to at most one triangle since it is in
a different original component from \(vw\).
Thus \(c_5-6c_4\le-132+24\cdot3+36<0\).
Without those six units the original estimate suffices.
This proves the theorem.

## Checks and boundaries

The [checker](../scripts/jones-pair-components.py)
verifies (4) by rational series, tests the path and star
substitutions, and exercises the diagram reduction.
The [diagram command](../scripts/jones-sparse-cycles.py)
also implements the test after erasures.

~~~sh
python3 -S scripts/jones-pair-components.py
python3 -S scripts/jones-sparse-cycles.py --self-test
~~~

[Lean](../Proofs/JonesPairComponents.lean) checks the
arithmetic of (2)–(4) and the last inequalities. The
diagram reductions, the rank argument for extra
coordinates and the color expansions are paper proofs.
For a vertex in a nontrivial outside component meeting
two pairs see the [additional color identities](jones-overlapping-pairs.md#the-two-color-identities).
