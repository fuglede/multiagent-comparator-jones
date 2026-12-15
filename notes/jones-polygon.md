# Jones detection for polygon dissections with both signs on both sides

Use any polygon with distinct noncrossing diagonals, retaining
all boundary edges. Let \(H\) be this plane graph. Its incidence
graph \(G\) has a vertex for each vertex and each edge of \(H\).
Join a vertex to each of its incident edges. Use \(G\) as
the graph of odd half-lengths in the [derivative test at \(\mathrm i\)](jones-at-i.md).
In particular, one can [realize this graph](jones-four-moments.md#overlapping-cycles-and-a-strictly-fourth-order-example)
with arbitrary signed twist lengths twice odd integers.

**Theorem (paper).** Either of the following conditions excludes
Jones one, with arbitrary choices of signs and odd half-lengths.

* The number of bounded faces of \(H\) is odd.
* At most one triangular face shares just one edge with
  the other bounded faces.

This includes every quadrangulation and every dissection into
polygons of size at least four. The test only needs \(G\) as
the odd graph of one original component, possibly after deleting
isolates and pairs of vertices with identical neighborhoods.
Even half-lengths outside \(G\) in that component are unrestricted.

We give an exact formula even outside these cases. There are
[infinite families](#why-the-derivative-can-vanish) with an
even number of faces where both parts of the derivative vanish.
The [second derivative](jones-polygon-second.md) gives an
exponential lower bound on twist lengths for a Jones-one
candidate in that family.

## Incidence graphs and cycle rank

First allow any loopless multigraph \(H\) with \(n\) vertices
and \(m\) edges. Write \(c(A)\) for the number of components
of a spanning subgraph with edge set \(A\), including isolates.
Write \(\nu(A)=|A|-n+c(A)\) for its cycle rank.
For edge parameters \(p_e\) define the linear functional
\[
  \mathbb E_p h=\sum_{A\subseteq E(H)} h(A)
      \prod_{e\in A}p_e\prod_{e\notin A}(1-p_e).
\]
The usual independent edge identities are polynomial identities
and work here with \(p_e>1\). For the additive invariant
[\(P\)](jones-at-i.md#an-additive-graph-invariant) we have
\[
              \boxed{\quad P(G)=\mathbb E_2\nu .\quad}           \tag{1}
\]
More generally, if edge \(e\) is replaced by a path of length
\(2s_e\), use \(p_e=2^{s_e}\) in (1).

To prove the incidence case use the [binary colors](jones-at-i.md#the-two-parts-of-the-derivative)
at \(D=2^j\), with weight \(f(a)=2/D-[a=0]\).
Summing over the color at a degree-two vertex between
colors \(x,y\) gives \(2[x=y]-1\). Expand these products,
choosing equality on \(A\). Each component of \(A\) of
size \(d\) now gives a factor
\[
    g_d(D)=\sum_a f(a)^d=(2/D-1)^d+(D-1)(2/D)^d .
\]
Thus \(Z_G(D)=\mathbb E_2\prod_B g_{|B|}(D)\), with \(B\)
ranging over the components. The formula holds identically
because it holds at infinitely many powers of two.
We have \(g_d(2)=1\) and \(2g'_d(2)=2-d-[d=1]\).
The weighted number of isolated vertices is
\(\sum_v(-1)^{\deg_H v}=2e_0(H)-n\), with \(e_0\) counting
even degrees. Therefore
\[
 Z_G(2)=1,\qquad Z'_G(2)=\mathbb E_2 c-e_0(H).
\]
Since \(e_0(G)=e_0(H)+m\) and \(|E(G)|-|V(G)|=m-n\),
this gives \(P(G)=\mathbb E_2 c+2m-n=\mathbb E_2\nu\).
For longer paths the right side is affine in each \(p_e\).
Doubling \(p_e\) gives twice the previous value minus the
value with that edge deleted. This agrees with
[three-edge subdivision](jones-at-i.md#inserting-three-edges)
since deleting one edge of the old path leaves only pendant
trees. This proves the generalization by induction.

### Computing the formula on knot diagrams

One can compute (1) by series and parallel reduction.
Merging two parallel edges of parameters \(p,q\) replaces
them by \(p+q-pq\) and adds \(pq\) to the answer, since
having both contributes one extra cycle. Suppressing a
degree-two vertex with two distinct neighbors just replaces
the two incident edges by one of parameter \(pq\).
Having either edge absent gives the same cycle rank as
deleting both. Delete leaves and isolates freely.

For graphs coming from the knot test these rules always
suffice when one part of a cyclic block consists of degree-two
vertices. To see this, restrict to that block. By the
[checkerboard tree](jones-common-divisor.md#the-tree-and-its-paths)
we can present one part as tree edges and the degree-two part
as added edges with two-edge paths in the tree. The roles
can be exchanged by plane duality. The compressed graph
\(H\) has the tree edges as its vertices. It has no cut
vertex since its subdivision is a block.

For a tree edge \(x\), all the edges adjacent to it in \(H\)
must meet it at the same endpoint in the tree. Otherwise
deleting \(x\) separates the neighbors on the two sides,
as adjacency in \(H\) requires a common tree endpoint.
Connectivity now gives a common endpoint for all tree edges.
Thus the tree is a star. Removing the center from the plane
drawing leaves \(H\) with every vertex incident to one face.
After merging parallel edges, this gives a polygon dissection
or a single edge. Indeed the boundary of the common face
in a simple block with at least three vertices is a cycle
visiting every vertex. Such a polygon has a vertex of degree
two by taking a face incident to at most one diagonal.
The reductions preserve outerplanarity. More generally
one may take an end block of any remaining component and
choose a vertex of degree at most two other than its joining
vertex. This proves termination.

## A recursion on the faces

Return to a simple dissection. Join bounded faces across
the diagonals to form a tree \(T\). For a face \(v\) of
length \(\ell_v\) set \(a_v=2^{\ell_v-2}\). Then
\[
  \frac{P(G)}4 =
     \sum_{\varnothing\ne W\subseteq V(T),\ T[W]\text{ connected}}
                      (-1)^{|W|-1}\prod_{v\in W}a_v.              \tag{2}
\]
Indeed by Euler's formula \(\nu(A)\) counts bounded faces
of the spanning subgraph. These are components of the dual
graph on the **absent** edges that miss the outside face.
A given connected \(W\) is such a component precisely if
its \(|W|-1\) internal diagonals are absent and its
\(\sum_{v\in W}\ell_v-2(|W|-1)\) boundary edges are present.
By (1) these have weights \(-1\) and \(2\) respectively,
which proves (2).

Root \(T\) anywhere. Write \(T_v\) for the descendant subtree
including \(v\), and \(t_v=|T_v|\). Define
\[
     U_v=a_v\prod_{w}(1-U_w),\qquad F_v=U_v+\sum_w F_w,           \tag{3}
\]
where \(w\) ranges over children. Then \(U_v\) sums (2) within
\(T_v\) over sets containing \(v\), and \(F_v\) sums over all
sets there. At the root write \(F=F_{\mathrm{root}}\).
By (2) and the [derivative formula](jones-at-i.md#the-two-parts-of-the-derivative),
\[
      P(G)=4F,\qquad
      \tfrac12\operatorname{Im}\mathcal L=4F-2m+o,                \tag{4}
\]
where \(o\) is the number of odd-degree vertices of \(H\).
Here \(2m-o>0\) since \(H\) has minimum degree two.

### Odd number of faces

Put \(x_v=|U_v|\) and \(A_v=\sum_{w\in T_v} a_w\).
Induction gives \(x_v\ge2\) and
\(\operatorname{sign} U_v=(-1)^{t_v-1}\), since each
child changes the sign by \((-1)^{t_w}\).
We claim
\[
        F_v\ge A_v-2x_v[t_v\text{ even}].                       \tag{5}
\]
For a child with even \(t_w\) the factor in (3) is
\(1+x_w\). Every other factor has absolute value at least one.
Consequently
\[
                 x_v\ge a_v+2\sum_{w:\ t_w\text{ even}}x_w.
\]
Use this in \(F_v+2x_v[t_v\text{ even}]=x_v+\sum_w F_w\)
and apply (5) at the children. This proves (5).

With an odd number of faces we obtain
\[
        F\ge\sum_v 2^{\ell_v-2}\ge\sum_v(\ell_v-1)=m-1 .
\]
The last equality counts boundary edges once and diagonals
twice before subtracting the number of faces.
Thus \(4F-2m+o\ge2m-4>0\).

### At most one triangular end face

For an even number of faces, root \(T\) at the triangular
leaf if there is one, and otherwise at any leaf.
Every other leaf has length at least four. We prove that
every nonroot vertex has
\[
     x_v\ge4,\qquad
     \operatorname{sign} F_v=\operatorname{sign} U_v,\qquad
                     |F_v|\le 2(x_v-2).                         \tag{6}
\]
At a leaf use \(F_v=U_v=a_v\ge4\).
With one child \(w\), the signs of \(U_v\) and \(F_w\)
are opposite and \(x_v\ge2(x_w-1)>|F_w|\). This gives
the desired sign and \(|F_v|\le x_v\le2(x_v-2)\).
With at least two children use
\[
 x_v\ge 2\prod_w (1+(x_w-2))
        \ge 2\left(1+\sum_w(x_w-2)+4\right).
\]
Here one quadratic term alone contributes at least four.
Thus \(\sum_w|F_w|\le x_v-10\), proving (6).
The one-child argument also works at the root, whose
weight can be two. Since the tree has even order we get
\(F<0\), so (4) is strictly negative. This completes the proof.

## Why the derivative can vanish

Start with an even number \(t\ge4\) of triangles in a zigzag.
Use vertices \(0,\ldots,t+1\) and edges at distance one or
two in the index order, gluing successive triangles
\((i,i+1,i+2)\) along their common edges. The only odd degrees
are at \(1,t\). Here \(m=2t+1\) and the face tree is a path.
Thus
\[
  F_0=2\sum_{j=1}^t(t+1-j)(-2)^{j-1}
      =\frac{2(3t+2-2(-2)^t)}9<0 .
\]
Choose an end triangle with tip \(v\) and other vertices
\(u,w\) of odd and even degree respectively, initially
\((u,v,w)=(1,0,2)\). Glue one new triangle to each of
\(uv,vw\). This replaces \(u\) by \(w\) among the odd
vertices. The new triangle on \(vw\) has an odd vertex \(w\)
and an even vertex \(v\), so we can repeat.

Each move adds four edges and increases \(F\) by four.
Indeed root the tree away from the chosen leaf. Its \(U\)
remains two since the two new factors in (3) are both
minus one. Each new leaf adds two to \(F\). Hence the
right side of (4) starts at \(4F_0-4t\) and increases
by eight at every step. After exactly \((t-F_0)/2\)
moves it vanishes.

Give every vertex of \(G\) half-length one except for
one odd-degree vertex \(u\) with half-length minus one.
Equation (1) of the [derivative test](jones-at-i.md#the-two-parts-of-the-derivative)
now gives \(V(\mathrm i)=1\) and \(V'(\mathrm i)=0\).
On the other hand the [second moment at one](jones-four-moments.md)
is \(-6(2m-2\deg_H u)<0\) using the final graph.
These examples have nonconstant Jones polynomial.

## Checks

The [checker](../scripts/jones-at-i.py) implements (1)
by series and parallel reduction on each eligible block.
It compares the result for a triangulated pentagon and for
a triangle joined to a square with the direct binary state
sum. It checks the vanishing construction for \(t=4,6,8\).

~~~sh
python3 -S scripts/jones-at-i.py --self-test
~~~

[Lean](../Proofs/JonesPolygon.lean) checks the scalar reduction
identities and proves both tree bounds by induction. Its first
relation builds (3) by attaching children one at a time.
The second builds the same evaluations with leaves of weight
at least four, allowing the root weight to be two once it has
a child. Lean also verifies the two-leaf step and the final
cancellation. The color calculation, planar graph
arguments and knot applications are paper proofs.
