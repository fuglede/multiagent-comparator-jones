# An extra cycle through an edge outside the triangles

**Theorem (paper).** Suppose every negative crossing of a classical
knot diagram interlaces just two crossings, both positive. As before,
let \(G\) be the interlacement graph on their distinct neighborhood
pairs. Let \(T\) keep just the edges of \(G\) belonging to triangles.
If the triangles form a basis of the binary cycle space of **\(T\)**,
the Jones polynomial detects the unknot.

This allows arbitrarily many additional edges and cycles in \(G\).
In particular, combined with the [rank bound](jones-pair-twins.md#strategy-and-notation)
and [chord heights](jones-chord-heights.md), the only remaining case
with independent triangles on a connected interlacement summand is
\[
               \rho(G)=\rho(T)=t+1 ,
\]
where \(\rho\) denotes cycle rank and \(t\) the triangle count.
Every nonbridge then belongs to a triangle. The
[forest](jones-forest-neighborhoods.md) and
[wheel block](jones-wheel-blocks.md) tests still apply there.

The new step is a bound on induced paths of lengths three and four
between two vertices in a graph with a triangle basis. It uses
the ranks of subgraphs near the two vertices and the negative
contribution of triples of common neighbors.

## Which cycles need to be counted?

Work in a connected interlacement summand with \(c_2=c_3=0\),
writing \(c_j=[h^j]V(e^h)\). We may assume a wheel occurs, by
the forest theorem. Independence excludes \(K_4\), so there are
at least four triangles and at least one diamond, a pair of triangles
sharing an edge. The rank bound gives \(t\le\rho(G)\le t+1\).
At rank \(t\) the chord height proof applies. At rank \(t+1\)
some nonbridge \(uv\) is outside the triangles, since
\(\rho(T)=t\). Deleting \(uv\) gives a graph \(H\) with a triangle
basis. The distance between \(u,v\) in \(H\) is at least three.

Use the original chord word of \(G\). We do not need a chord word
for \(H\). Call an induced cycle of \(G\) **old** if it avoids
the edge \(uv\). Every such cycle is spanned by triangles of \(H\).
The [height calculation](jones-chord-heights.md#the-two-descents)
therefore works around it. Each rim edge belongs to a triangle,
the increments sum to zero, and there are two descents. More
generally these facts hold for any induced cycle whose oriented
boundary lies in the rational span of triangle boundaries.

There are **no old pentagons**. We detail why the
[eight-chord argument](jones-chord-heights.md#the-eight-chords-around-a-pentagon)
still works, since the deleted edge might join auxiliary vertices.
Use its notation \(a,b,c,d,e\), with \(ea\) the single backwards
edge. A chord on \(bc\) that gives the forward direction runs
from \(q_1\) to a disjoint gap. It cannot see \(a\) or \(d\).
Indeed either would make it give the backwards direction on
\(ab\) or \(cd\), by the same gap rule. This forces \(p_4\).
Similarly a chord on \(cd\) runs to \(p_0\) from \(q_2\).
A chord on \(ab\) cannot see \(c\), leaving \(p_3,p_4,q_3\) as
before, and one on \(de\) cannot see \(c\), leaving \(p_0,p_1,q_0\).
The choices \(q_0p_4,q_3p_0\) would interlace and both see
\(a,e\), giving a \(K_4\) in \(G\). Thus one of the same two
eight-letter words occurs. But at rank \(t+1\) the
[links on components](jones-overlapping-pairs.md#there-is-only-one-overlap)
have no cycle. Every outside support restricted to this component
is a clique. The interval table gives no such support meeting two
letters of \(A,B,T\), contradicting plane parity on that triangle.
This also excludes any pentagon in the rational triangle span
at rank \(t+1\).

Write \(D\) for the sum of \(\binom{m_{ij}}3\) over nonadjacent pairs
in \(G\), where \(m_{ij}\) counts common neighbors. Write \(A,B\)
from now on for the numbers of induced paths in \(H\) from \(u\)
to \(v\) of lengths three and four. They correspond exactly to
induced squares and pentagons using \(uv\). We claim the
[five-vertex score](jones-wheel-blocks.md#a-more-general-test-with-counts)
satisfies
\[
                     R_{60}\le60A+30B-36D.                       \tag{1}
\]
Indeed each old square has two forward edges. Use the
[square argument](jones-chord-heights.md#paying-for-the-squares)
with **30** from each of the two five-sets for a square without
a hub, or 60 from a wheel with that rim. Here the available
contributions are as follows.

| Graph on the nonadjacent pair and three common neighbors | Magnitude | Maximum used on old squares | Number of times in \(D\) |
|---|---:|---:|---:|
| \(K_{2,3}\) | 60 | 0 | 1 |
| \(K_{2,3}\) with two leaves joined | 96 | 60 | 1 |
| Four-spoke wheel | 192 | 60 | 2 |

These are all possibilities by absence of \(K_4\). This leaves
at least 36 per occurrence, proving (1).

It suffices to show
\[
                 60A+30B-36D < 48+6t+30q ,                      \tag{2}
\]
where \(q\) counts diamonds. Indeed the
[upper rank estimate](jones-wheel-blocks.md#reduction-and-the-upper-rank)
then gives \(c_5-6c_4<0\). At original rank \(t+1\) all further
links are tree links and no nonclique correction is needed.

## A subgraph bound for diamonds

In a block \(Q\) of \(H\) with \(s\) triangles on \(n\ge3\)
vertices, set \(w=s-n+2\). Recall the
[block facts](jones-wheel-blocks.md#a-link-in-a-graph-with-a-triangle-basis).
Every neighborhood within the block is connected, every edge
is in a triangle, and the triangles are connected by steps
sharing edges. Moreover \(w\ge0\), and the number of diamonds
in the block is at least \(s-1+w\).

If \(F\) is any connected subgraph with at least one edge,
\(h\) vertices and rank \(r\), then
\[
                     s\ge r,\qquad w\ge r-h+2 .                  \tag{3}
\]
For the second bound, start with a triangle on an edge of \(F\)
and order the remaining triangles by sharing an earlier edge.
Each vertex outside \(F\) first appears in a distinct triangle.
Those \(n-h\) triangles are independent even after projecting
their boundaries onto the edges outside \(F\). Indeed the last
one in any nonempty selection contains an edge at its new vertex
that no earlier triangle uses. Thus together with a cycle basis
of \(F\) they give \(n-h+r\) independent cycles in \(Q\), as
required.

## Terminals in one block

Suppose \(u,v\) lie in the same block \(Q\) of \(H\). All simple
paths between them stay in the block. Let \(U,V\) be their
respective neighborhoods there and \(d=|U|+|V|\). These sets are
disjoint and \(d\ge4\). The \(A\) paths of length three correspond
to edges between \(U,V\). Let \(Z\) consist of all remaining
vertices apart from the terminals that see both sides. For \(z\in Z\)
write \(a_z,b_z\) for its neighbor counts on the two sides. Then
\[
              B\le\sum_z a_z b_z,\qquad
              D\ge\sum_z\left(\binom{a_z}3+\binom{b_z}3\right).
\]
The middle vertex of an induced length-four path belongs to \(Z\).
The second bound uses the pairs \(u,z\) and \(v,z\).

Assume \(A+|Z|>0\). Make a connected subgraph from the terminal
stars, a spanning tree in each of \(U,V\), the \(A\) edges
between them, and all \(a_z+b_z\) edges from each \(z\) to the
two sides. Its order and rank are
\[
         h=2+d+|Z|,\qquad
         r=A+d-3+\sum_z(a_z+b_z-1).
\]
Thus (3) gives \(w\ge A-3+\sum_z(a_z+b_z-2)\).
The right side of (2) is at least \(18+36r+30w\).
Subtracting its left side gives a lower bound
\[
              6A+36d-180+\sum_z F(a_z,b_z),                      \tag{4}
\]
where
\[
    F(a,b)=66(a+b)-96-30ab+36\left(\binom a3+\binom b3\right).
\]
For positive integers \(a,b\), \(F(a,b)\ge6\). Indeed use
\(30ab\le15(a^2+b^2)\). At \(a=1+x\) the resulting one-variable
expression is
\[
         66a-48-15a^2+36\binom a3=3+3x(2x^2-5x+10)\ge3 .
\]
This proves (2) for \(d\ge5\).

When \(d=4\), both \(U,V\) are edges. If some \(a_z=b_z=2\),
then \(F(2,2)=48\) already suffices in (4). Otherwise
\(36(a_z+b_z-1)\ge30a_zb_z\) at every \(z\). Using \(w\ge0\)
gives the lower bound \(54-24A+36D\) for the difference in (2).
There are at most three cross edges, by absence of \(K_4\).
If there are three, some \(x\in U\) sees both members of \(V\).
The nonedge \(xv\) in \(G\) has at least three common neighbors,
including \(u\). Thus \(D\ge1\) and the difference is positive
in all cases.

## Terminals in different blocks

Follow the unique route in the block tree of \(H\). Within each
block the two successive terminals must be joined by an induced
path. Adjacent terminals contribute just their edge. The sum of
the within-block distances must be three or four to contribute.
If all steps are edges then \(60A+30B\le60\), so use \(q\ge1\)
and \(t\ge2\).

In a block with nonadjacent terminals and \(s\) triangles let \(c\)
count their common neighbors, \(P\) their induced paths of length
three. Then
\[
           s\ge2,\qquad s\ge2c-2,\qquad P>0\ \Longrightarrow\
                         s\ge c+P+1.                             \tag{5}
\]
Indeed a single triangle would give adjacent terminals. For
\(c>0\), take one terminal star of degree \(l\), a spanning tree
on its neighbors, and the \(c\) edges from the second terminal to
the common neighbors. The rank is \(l+c-2\). For the last bound
take both terminal stars and the \(P\) edges joining exclusive
neighbors on opposite sides. The rank is \(c+P-1\).
Connectivity in the two neighborhoods adds at least two further
edges, one within each exclusive side or connecting it to the
common neighbors. Each exclusive side is nonempty, and each
neighborhood has size at least two.

* **One distance three.** There is one further edge, so only
  \(B=P\) can contribute. Use \(30P<18+36s\).
* **One distance two.** For two further edges only \(B=c\)
  contributes. Use \(30c\le15(s+2)<18+36s\). For one further
  edge we have \(A=c,\ B=P\). The terminals of this block
  have one additional common neighbor in \(G\) via that edge
  and \(uv\). They remain nonadjacent. Hence
  \[
       60c-36D\le 60c-36\binom{c+1}3\le84 .
  \]
  The last expression before the bound takes its maximum at two,
  by consecutive differences. Since \(P\le s-2\) by (5), adding
  \(30P\) still gives less than \(18+36s\).
* **Two distances two.** There are no further edges. The two
  blocks give distinct terminal pairs still nonadjacent in \(G\).
  Here \(A=0,\ B=c_1c_2,\ D\ge\sum_i\binom{c_i}3\).
  For each block
  \[
            6s+30(s-1)+36\binom c3 \ge 15c^2-18 .
  \]
  This follows at \(c=1\) from \(s\ge2\), and at \(c=2+x\)
  from \(s\ge2c-2\) with difference at least
  \(6x^3+3x^2+24x\). Now \(30c_1c_2\le15(c_1^2+c_2^2)\),
  and the constant 48 in (2) exceeds \(2\cdot18\).

This proves (2). In the new case the two vanishing coefficients
therefore force a difference from one by degree five. Applying
the [unit argument](jones-sparse-negative.md#the-remaining-graphs)
on all summands proves detection.

## Examples and checks

In the [wheel example](jones-wheel-blocks.md#example-and-checks)
replace the first consecutive segment \(1\,3\) in the base word
by one of the following. All letters are positive, and the numbers
use the usual pair replacement with internal bits zero. The new
path joins the opposite rim vertices 1 and 3.

| Segment | Negative multiplicities from 0 | Crossings | \((A,B)\) | \((c_4,c_5)\) |
|---|---|---:|---|---|
| \(5\,1\,3\,5\) | \(3,4,3,6,6,2\) | 38 | \(3,0\) | \(132,-24\) |
| \(5\,1\,y\,6\,5\,y\,3\,6\) | \(3,4,3,6,6,3,3\) | 45 | \(0,3\) | \(78,30\) |

Take \(uv\) to be the edge between 1 and 5. The plane bits from
the wheel example extend by zero on the new pairs and one on their
negative neighbors and \(y\). Both examples have \(t=4,\rho(G)=5\),
\(\rho(T)=4\) and \(c_2=c_3=0\).

The [checker](../scripts/jones-cycle-edge.py) compares the two
expansions with the full binary sum. It also checks the graph
bounds on examples in one and two blocks.
[Lean](../Proofs/JonesCycleEdge.lean) checks the numerical
inequalities. The path arguments and their use in the Jones
polynomial remain paper proofs.

~~~sh
python3 -S scripts/jones-cycle-edge.py
lean Proofs/JonesCycleEdge.lean
~~~
