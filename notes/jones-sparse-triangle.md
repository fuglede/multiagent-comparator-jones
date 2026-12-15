# One triangle and a fifth-order Jones obstruction

Use [the notation for negative crossings with two neighbors](jones-sparse-negative.md).
Each negative crossing interlaces exactly two crossings,
both positive. Its neighborhood is one of the disjoint
pairs \(H_i\). Join pairs with all four interlacements
to obtain a simple graph \(G\). Let \(J\) consist of all
positive crossings outside the pairs.

**Theorem (paper).** Suppose the interlacement graph is
connected, there are no opposite-sign equal rows, and \(G\)
has exactly one triangle. Write
\[
                        V_K(e^h)=1+\sum_{j\ge2} c_j h^j .
\]
Then **if \(c_2=c_3=c_4=0\), we have \(c_5<0\)**.
In particular \(V_K\ne1\).

The theorem allows all the lengths to vary. A member of
\(J\) may see any number of pairs. For use on an arbitrary
diagram, first erase nugatory crossings and opposite-sign
equal rows, and separate connected summands as in the
[reduction](jones-sparse-negative.md#the-remaining-graphs).
The hypotheses are tested **after** these steps. Together
with the [triangle-free theorem](jones-sparse-cycles.md)
this gives detection whenever the graph on pairs has at
most one triangle in each reduced connected summand.
In particular one triangle in the original graph suffices,
since erasures can only remove pairs and their edges.
The [many-triangle calculation](jones-many-triangles.md)
extends the centered expansion below to an unbounded
number of edge-disjoint triangles at cycle rank \(t+1\).

We first treat the case where \(J\) has no edges.
The [last reduction](#interlacing-positives-outside-the-pairs)
then extends the calculation to arbitrary \(J\).

## The two ways to pay for a triangle

Write \(n,m\) for the numbers of vertices and edges of \(G\),
and \(\Delta\) for its unique triangle. Each \(z\in J\)
has neighborhood the union of the pairs indexed by a set
\(S_z\). Its size in pairs is at least two by connectivity
and the equal-row condition. Write
\[
 l_i=|\{z:i\in S_z\}|,\qquad
 x_i=(2\deg(i)+l_i+\chi_i-b_i)/2 ,
\]
where \(b_i\) is the negative length and \(\chi_i\) records
the internal edge of \(H_i\). The \(x_i\) are integers by
even degrees. Put \(N=\sum_z |\{\text{nonedges inside }S_z\}|\).

Suppose \(c_2=c_3=0\), equivalently \(v_2=v_3=0\).
The [counts of mixed edges and triples](jones-sparse-negative.md#several-negative-classes)
give the exact equations
\[
                  \sum_i x_i=m,\qquad
                  \sum_i x_i(x_i-1)+N=2.                        \tag{1}
\]
Indeed the deficit in that note is \(-2x_i\).
The only omitted positive triples are forks centered
in \(J\) between two nonadjacent pairs, two per nonedge
by the opposite directions to each pair. There are no
edges inside \(J\).

In the [binary basis](jones-sparse-cycles.md#summing-out-one-coordinate-per-pair)
the label of \(z\) is \(\sum_{i\in S_z}\beta_i\), and the
edge of the form between \(\beta_i,\beta_j\) is
\[
            {\bf1}_{ij\in E(G)} + |\{z:i,j\in S_z\}|\pmod 2 .
\]
This follows by the same outer product calculation. The
basis is still valid, since these rows are sums of negative
rows. The indices of any one \(S_z\) must have the same
color in the auxiliary bipartite graph. Thus the displayed
entry vanishes whenever the count is positive. Consequently

* on an edge the count \(a_{ij}\) is zero or odd,
* on a nonedge the count is even,
* around any cycle the number of zero lengths is even.

There are now two cases. Use \(o\) to denote a vertex with
\(x_o=0\) when present.

1. **One exceptional vertex.** If \(N=0\), the sets \(S_z\)
   are cliques and \(G\) is connected. Thus \(m\ge n\).
   One \(x_i\) is \(2\) or \(-1\), all others zero or one.
   The sum forces a vertex \(p\) with \(x_p=2\), and at
   most one zero. Thus \(m=n+1\) without \(o\), \(m=n\)
   with \(o\).
2. **One exceptional nonedge.** If \(N=2\), the same nonedge
   \(uv\) occurs twice. All \(x_i\) are zero or one.
   Adding \(uv\) connects \(G\), so \(n-1\le m\le n\).
   There is again at most one zero, with \(m=n-1\) if
   present. If \(G\) is connected it is unicyclic with
   no zero. If disconnected it has two components
   separated by \(uv\).

These exhaust (1) by evenness. In both cases each \(S_z\)
is an edge or the triangle, with two possible extra sets
in case 2. Such a set is \(uv\) or \(u,w,v\) with \(w\)
a common neighbor. A larger set missing only \(uv\) would
give two triangles. When \(u,v\) are in the same component
there is at most one common neighbor because \(G\) has
just one cycle, a triangle.

## A centered form of the color sum

We give details of the expansion to make the order-five
test reproducible. As in the
[color calculation](jones-sparse-cycles.md#summing-out-one-coordinate-per-pair),
take \(X=-e^h,\ q=2-X-X^{-1}\),
\(C=(1-X^2)/q,\ H=C+X^2,\ B=(q-1)C\). Use colors in
\(\mathbb F_2^k\) at \(q=2^k\) and continue the resulting
rational identities in \(X\). Write \(I(y)={\bf1}_{y\ne0}\),
\(f(y)=X^{2I(y)}\) and define
\[
 Z=H+B X^2,\quad Z_2=H+B X^4,\quad
 \pi(0)=H/Z,\quad \pi(y)=CX^2/Z\ (y\ne0),\quad P=B X^2/Z.
\]
Use the product of \(\pi\)'s for expectations. Its mass is
one and \(\mathbb E I=P\). The weights can be signed.

After summing out the \(\alpha_i\)'s, divide each positive
label weight outside the pairs by \(X^{I(y)}\) at every
incident vertex \(y\). For a two-element set with multiplicity
\(a\), this leaves a weight \(W'_a(y,z)\) equal to one if
either color is zero. For two nonzero colors it is
\(X^{-2a}\) on equality, \(X^{-a}\) otherwise. A zero-length
**edge** has instead the character weight
\(W'_0(y,z)=(-1)^{y\cdot z}\). The single-site weight left
over is \(H\) at zero, \(C X^{-2(\deg(i)-x_i)}\) elsewhere.
This follows by substituting \(b_i-\chi_i=2\deg(i)+l_i-2x_i\).

Temporarily replace every three-element set by its three
pairs using the divided weights. We will correct for this
below. On each edge use the kernel
\[
                   K_a(y,z)=\frac{Z W'_a(y,z)}{f(y)f(z)} .
\]
The complete sum for this replacement is
\[
 Z^{n-m}\mathbb E\left[
   \prod_i f(y_i)^{x_i-1}
   \prod_{ij\in E(G)} K_{a_{ij}}(y_i,y_j)
   \ \cdot W'_2(y_u,y_v)\right],                                \tag{2}
\]
omitting the last factor in case 1. This identity follows
by collecting powers at each vertex. Write
\[
 K_a=1+R_a+\gamma_a I(y)I(z),\qquad \gamma_0=0,
\]
where for \(a>0\)
\[
 \gamma_a=\frac{Z X^{-4}}{q-1}
   \left(X^{-2a}-X^{-2}+(q-2)(X^{-a}-X^{-1})\right).
\]
The operator \(R_a\), acting by summing the second variable
against \(\pi\), kills constants. Indeed subtracting the
\(\gamma_a\) term makes the sums on each color class
(zero and nonzero) the same as for \(a=1\). For lengths
zero and one the constant-row-sum property is exactly
[the leaf calculation](jones-sparse-cycles.md#leaf-and-cycle-matrices).
The following action on the other two spaces follows by
summing a row.

* On \(I-P\) the eigenvalue is \(L=H(1-X^{-2})\).
* On functions zero at zero with sum zero it is
  \(M_a=C X^{-2-2a}(1-X^a)\) for \(a>0\), and the
  operator is \(C X^{-2}F\) for \(a=0\), where the
  character matrix satisfies \(F^2=q\,\mathrm{Id}\).

In particular a simple cycle of length \(r\) using only
\(R\)'s has expectation
\[
   T_r=L^r+(q-2)(q C^2 X^{-4})^{z/2}
                  \prod_{a>0\text{ on cycle}}M_a,               \tag{3}
\]
where \(z\) is the number of zero lengths. It starts with
\((2^r+2(-1)^r)h^r\). Write \(T=T_3\) for \(\Delta\).

At each exceptional vertex \(i=p,o\) normalize the factor
\(f^{x_i-1}\) by its mean to give \(1+D_i\), where
\[
       D_i=\frac{g_i(I-P)}{1+P g_i},\qquad
       g_i=X^{2(x_i-1)}-1.
\]
In case 1 the prefactor including these means is \(Z_2/Z^2\).
In case 2 it is one, and we write \(W'_2=1+U\). The mean
of \(U\) is \(P^2 u\), with
\[
 u=\frac{X^{-4}+(q-2)X^{-2}}{q-1}-1,\qquad
                      1+P^2u=Z_2/Z^2 .                          \tag{4}
\]
Thus the same scalar occurs in both cases.

## Which terms survive

Expand in selected \(R\)-edges, \(\gamma I I\)-edges,
\(D\)-vertices and the possible \(U\)-edge. A term using
\(v\) distinct vertices has order at least
\[
           v+2\#\gamma+\#D+\#U .                                 \tag{5}
\]
Indeed an active color (nonzero) has weight \(O(h)\).
An \(R\)-edge costs at least one power at each zero end,
since \(Z=1+O(h^2)\) and \(f=1+O(h)\). A selected \(D\)
costs one power plus one more at zero. The other selected
edges require both ends active and cost the indicated
extra orders. These estimates survive the color sums.
To see regularity, expand tests for equality, zero and
binary linear relations by inclusion and exclusion. Each
remaining sum of characters over a subspace is the \(k\)-th
power of its one-bit sum. The linear constraints between
colors stay on one side of the bipartition. Thus we again
sum a bilinear character across two sides, obtaining a power
of \(q\). All scalar denominators here are units at \(h=0\).

A leaf of the selected graph incident only to an \(R\)-edge
must carry \(D\), by centering. An isolated \(D\) also
vanishes. Thus each nonzero connected contribution costs
at least three orders, and through order five we need only
one connected contribution at a time. Use the common base
term
\[
                       (Z_2/Z^2)(1+T).                          \tag{6}
\]
In case 2 this incorporates the lone \(U\)-edge. The product
of its mean with \(T\) costs six orders, so a connected
interaction between them must still be counted.

For use below, let
\[
 A=\sum_{e\subset\Delta}a_e,\quad
 Q_a=\begin{cases}3(a^2-1)/4&a>0,\\0&a=0,\end{cases}\qquad
 Q=\sum_{e\in E(G)} Q_{a_e}.
\]
Write \(c\) for the number of sets \(S_z=\Delta\).
A **contact** means \(o\) adjacent to \(p\) in case 1,
or \(o\) equal to an endpoint of \(uv\) in case 2.
Indicators of conditions on absent vertices are zero.
We claim that the fourth coefficient equals
\[
\begin{split}
 c_4={}&-9+3A-6c+Q+18\,\#C_4(G)\\
       &+12\left({\bf1}_{p\in\Delta}-{\bf1}_{o\in\Delta}
                          +{\bf1}_{\rm contact}\right)
              +18\,{\bf1}_{\operatorname{dist}(u,v)=2}.          \tag{7}
\end{split}
\]
Here cycles are unoriented. We verify the terms and record
the order-five contributions at the same time. In the
order-five counts we may already assume the consequences
of (7) proved just below, in particular no four-cycle,
\(p\notin\Delta\), and no common neighbor of \(u,v\).

### Pure cycles and vertex factors

Formula (3) gives \(18\) for each four-cycle at order
four and \(30\) for each five-cycle at order five.
A connected simple graph on at most four vertices with
minimum degree two must be a cycle here, since an extra
edge would give two triangles. Without four-cycles the
same holds on five vertices. Indeed a five-cycle with a
chord gives a four-cycle. If the longest cycle is a
triangle, an additional path between its vertices or
another cycle is impossible on those five vertices.
These are all pure \(R\)-terms by (5).

For (6), the fourth coefficient is \(-9+3A\).
With one \(D_i\) on the triangle its additional contribution
through degree five is
\[
      \frac{g_i}{1+P g_i}
            \left((1-2P)L^3+(1-P)(T-L^3)\right).                \tag{8}
\]
Indeed insert multiplication by \(D_i\) in the trace.
The mean of \(I-P\) on the squared eigenfunction
\((I-P)^2\) is \(1-2P\), and the complementary space
is supported on active colors. The fourth term in (8)
is \(12(x_i-1)\). A single \(D_i\) one edge away from the
triangle contributes \(24(x_i-1)\) at order five since
transport along that edge multiplies (8) by \(L=2h+O(h^2)\).
There is at most one such edge per vertex by uniqueness of
the triangle.

Two \(D\)'s on the ends of a path of length \(j\) give
\[
   P(1-P)L^j\frac{g_p g_o}{(1+P g_p)(1+P g_o)} .
\]
This is \(12h^4+60h^5+O(h^6)\) for \(j=1\) and
\(24h^5+O(h^6)\) for \(j=2\). These exhaust the paths
allowed by (5). A triangle with both \(D\)'s is excluded
at order five since \(p\notin\Delta\).

### A positive length greater than one

Each \(\gamma_a\) gives
\[
             P^2\gamma_a=Q_a h^4+(2-a)Q_a h^5+O(h^6).
\]
A \(D_i\) at an end adds \(2(x_i-1)Q_a\) at order five.
For the expansion, the parentheses in \(\gamma_a\) factor
as \((X^{-a}-X^{-1})(X^{-a}-X)\). This product starts with
\((a^2-1)h^2(1-ah)\). The remaining factor
\(P^2 Z X^{-4}/(q-1)\) starts with
\(\tfrac34 h^2(1+2h)\).
The only other possibility in (5) is a two-edge return path
of \(R\)'s between the endpoints, completing a triangle.
It gives \(P(1-P)L^2\gamma_a\), with fifth coefficient
\(-8Q_a/3\). Thus the entire fifth contribution from these
edges is at most \(Q\), since \(a\ge3\) whenever \(Q_a>0\)
and at most one endpoint can have \(x_i=2\).

### The exceptional nonedge

In case 2, selecting \(U\) with \(D_o\) at one end gives
\[
               P^2u\,\frac{(1-P)g_o}{1+P g_o}
                    =12h^4+60h^5+O(h^6).
\]
If \(o\) is one step from an endpoint, a single \(R\)-edge
to it multiplies this expression by \(L\), giving \(24\)
in degree five. There is only one possible endpoint in
the component of \(o\) since presence of \(o\) forces
disconnection in case 2.

A path of \(j\) ordinary \(R\)-edges from \(u\) to \(v\)
closed by \(U\) gives the sum of
\[
 P(1-P)u L^j,\qquad
 (q-2)\frac{C X^2}{Z}(X^{-4}-X^{-2})
      (qC^2X^{-4})^{z/2}\prod_{a>0\text{ on path}}M_a .
\]
This is the trace as in (3), using the two restrictions
of \(U\). The endpoints have the same bipartite color so
\(z\) is even. For \(j=2\) the fourth coefficient is
\(16+2=18\). For \(j=3\) the fifth is \(32-2=30\).
Finally a triangle touching one endpoint, the other
endpoint a leaf of the selected graph, gives \(24\)
at order five. Summing out the leaf inserts \(Pu I\)
at the triangle vertex, with \(Pu=4h^2+O(h^3)\) and
triangle trace \(6h^3+O(h^4)\). These are all ways to
use \(U\) through degree five after excluding distance
two. Indeed there are at most four vertices including
\(u,v\), and all leaves away from the ends require a \(D\).

### Restoring three-element sets

The replacement in (2) is exact unless all three colors
are active. With all three active, for multiplicity \(b\)
of a given three-element set the ratio of actual to
replacement weight is
\[
   X^{b(3+{\bf1}_{x+y+z\ne0}
             -{\bf1}_{x\ne y}-{\bf1}_{x\ne z}-{\bf1}_{y\ne z})}.
\]
This is \(X^{4b}\) if all agree, \(X^{2b}\) for two equal,
one for three distinct summing to zero, and \(X^b\)
for other distinct colors. The last case has a factor
\(q-4=O(h^2)\) in its count on these three vertices.

For the triangle, all lengths are odd if \(c>0\).
The correction to (2), through order five, is
\[
\begin{split}
 E_c=\frac{P^3 Z^3 X^{-12}}{(q-1)^2}\bigg[&
     X^{-2A}(X^{4c}-1)\\
 &+(q-2)\sum_{e\subset\Delta} X^{-A-a_e}(X^{2c}-1)
       +(q-2)(q-4)X^{-A}(X^c-1)\bigg].                         \tag{9}
\end{split}
\]
Include also the factor \(1+2h\sum_{i\in\Delta}(x_i-1)\)
from the exceptional vertices. Indeed the divided pair
weights give the displayed powers for the three equality
patterns and the three internal kernels supply
\(Z^3 X^{-12}\). The fourth coefficient is \(-6c\).

Here are details on the accuracy. The ratio minus one
costs at least one order on three active vertices, except
possibly in the last, distinct-color case. Even with
external factors this last case has a character sum
vanishing at \(q=4\), since there are no such triples
in \(\mathbb F_2^2\). The regularity argument after (5)
therefore gives two extra powers there. Once the distance-two
case has been excluded, any ordinary outside vertex meets
at most one vertex of \(\Delta\), so an extra \(R\)-edge
to a single outside vertex integrates to zero. A selected
\(U\) reaching outside needs an extra vertex and at least
one extra power. This proves the claimed accuracy of (9).

To check degree four before that exclusion, a three-element
set on \(u,w,v\) with \(uv\) missing in \(G\) has **zero**
fourth correction. The two ordinary lengths are odd, and
the third length is two. The three-equal term starts
with \(4b h\). The three choices with two equal give
\(2(-1-1+1)2b h\) in all, cancelling it. Simultaneous
corrections on distinct triples need at least four active
vertices and an extra power. This finishes (7).

## Finishing the obstruction

Let \(R=3A-6c+Q\). Then \(R\ge3\), since the triangle
has one or three positive odd edge lengths, and when
\(c>0\) each is at least \(c\). In (7), a four-cycle
would require case 1 without \(o\), or case 2 with
disconnected \(G\) and no \(o\), by the edge counts.
Distance two in case 2 also implies no \(o\). Either
would force \(c_4>0\). A vertex \(p\) on the triangle
also forces \(c_4>0\), since \(o\) on the same triangle
would give contact. Thus \(c_4=0\) implies

* no four-cycle, \(p\notin\Delta\), and no length-two
  path from \(u\) to \(v\),
* contact only if \(o\in\Delta\),
* \(R=9\) or \(21\), with \(R=9\) unless \(o\in\Delta\)
  and there is no contact.

In particular \(Q\le18\), and \(Q\le6\) without \(o\).
For \(c\ge2\) all three lengths are at least three, and
\(R\ge 3c+18>21\). Thus \(c\) is zero or one.
The table lists every possible unordered triple of lengths
with \(R\le21\). A length at least five already costs
\(Q_a\ge18\) and cannot occur. Two lengths of at least
three also exceed the budget.

| Triangle lengths | \(c\) | Fifth term of (6) | Fifth term of (9) | Fifth term of (8) for \(o\) on the triangle |
|---|---|---:|---:|---:|
| \(0,0,1\) | 0 | −102 | 0 | −72 |
| \(1,1,1\) | 0 or 1 | −138 | \(36c\) | −84 |
| \(0,0,3\) | 0 | −140 | 0 | −84 |
| \(1,1,3\) | 0 or 1 | −194 | \(54c\) | −96 |

These entries follow by multiplication in
\(\mathbb Q[h]/(h^6)\) using \(X=-\sum_{j=0}^5 h^j/j!\).
For instance \(P=-3h/2-9h^2/2+O(h^3)\),
\(L=2h+h^2+O(h^3)\). In the last column also add
\(12c\) from the vertex factor multiplying (9).
Thus (6) and (9) together give at most \(-102\),
and a vertex \(o\) on the triangle gives at most \(-72\)
more. The remaining contributions cannot reach zero.

* **Without \(o\).** At most two five-cycles or length-three
  paths from \(u\) to \(v\) can contribute, in total. Indeed
  in the connected case 2 the graph has just the triangle
  as cycle, so there are at most two simple paths. In the
  other cases there are no such paths and the cycle space
  has dimension two. One of the three nonzero elements
  is the triangle. Thus the bound here is \(60\).
  The possible \(p\) one step from the triangle or
  \(U\) touching the triangle adds at most \(24\).
  The length corrections add at most \(Q\le6\).
  In all, \(c_5\le-102+60+24+6<0\).
* **With \(o\).** The only cycle is the triangle. A path
  between \(p,o\) contributes at most \(60\) in all.
  Indeed \(p\) lies outside the triangle, so an adjacent
  pair has no second path of length two, and two different
  length-two paths would give a four-cycle. The bound is
  \(24\) without contact. In case 2 the same bounds hold
  for \(o\) at or one step from an endpoint of \(U\).
  There is again at most \(24\) from \(p\) near the triangle
  or \(U\) touching it. The term from \(o\) one step away
  is nonpositive. If \(o\in\Delta\) we obtain
  \(c_5\le-102-72+60+24+18<0\). Otherwise contact is
  impossible and \(c_5\le-102+24+24+18<0\).

This proves the assertion when \(J\) has no edges.

## Interlacing positives outside the pairs

We now allow arbitrary edges in \(J\). We first sharpen the
[triple inequality](jones-sparse-negative.md#several-negative-classes)
for **any** number \(t\) of triangles of \(G\). For each pair
\(H_i\) fix one member \(u_i\). Mark a vertex \(z\) in \(J\)
by \(s_i(z)=1\) if \(u_i\to z\), by \(-1\) if \(z\to u_i\),
and by zero for nonadjacency. For a component \(B\) of \(J\) put
\[
             L_i(B)=\sum_{yz\in E(B)}|s_i(y)-s_i(z)|.
\]
As before, \(S_z\) is the set of pairs that \(z\) sees,
\(N\) counts all nonedges in these sets with multiplicity,
and \(x_i=(2\deg(i)+l_i+\chi_i-b_i)/2\).
The full derivative identities are
\[
\begin{split}
 v_2&=v_2(J)+\sum_i x_i-m,\\
 v_3-4v_2+4t&=v_3(J)-4v_2(J)+2\sum_i x_i(x_i-1)
                            +2N+\sum_{i,B}L_i(B).               \tag{10}
\end{split}
\]
Indeed the missed forks centered in \(J\) with both
ends in pairs contribute \(2N\) as before. On an edge of
\(J\) with just one end seeing a given pair, the two
opposite directions to that pair give exactly one missed
fork. If both see it there are two triangles. Both were
counted at the pair when the two marks agree, and neither
was counted when the marks are opposite. These are all
remaining missed triples.

**Each incidence between a pair and a component with an
edge costs at least four.** That is, \(L_i(B)\ge4\)
whenever \(B\) has an edge and at least one nonzero mark.
To prove this, take the set \(S\) of vertices with nonzero
mark in \(B\). The cut of \(S\) has even size by balance
of \(J\). If it is empty, \(S=B\). The marks cannot all
agree, since starting at the overpass of \(u_i\) would
then give identical first-visit types throughout \(B\).
Its edges would all run forward in first-visit order,
contradicting balance. Thus the cut between signs has
at least two edges, each costing two.

If the cut of \(S\) has size two, both edges end at
the same outside vertex \(w\). Indeed \(w\) is not
adjacent to \(u_i\), and their common neighbors outside
\(J\) occur in whole pairs. Hence the number of neighbors
of \(w\) in \(S\) is even by the plane test. The cut has
one edge each way by balance. Let \(y,z\) be the two
ends inside \(S\). Their marks must be opposite. Start
at the overpass of \(w\), so the visits of \(y,z\)
between the two visits to \(w\) have opposite types.
The two visits to \(u_i\) lie on one side of \(w\)
and enclose one visit each of \(y,z\), which again
have opposite types. Thus if \(S\) is connected there
is a sign change along a path in \(S\), paying the
remaining two. In fact \(S\) is connected, since every
component of \(S\) needs a positive even number of cut
edges. Larger cuts already cost at least four.

### Only one component can have an edge

Take \(t=1\) and \(v_2=v_3=0\). Since all terms on the
right of the second identity in (10) are nonnegative,
at most one incidence just described can occur. By
connectivity every component of \(J\) has to meet a
pair. Thus if there is any edge in \(J\), exactly one
component \(B\) has edges, it meets just one pair \(H_i\),
and it uses all four in (10). In particular

* \(N=0\), every \(x_j\) is zero or one and \(G\) is
  connected, since all other components of \(J\) see
  cliques of pairs,
* \(v_3(J)=4v_2(J)\), so \(B\) is a triangle or a
  four-cycle by [positive equality](jones-sparse-negative.md#counting-on-a-positive-subword),
* \(v_2(J)=1\), hence \(\sum_j x_j=m-1\).

Write \(S\) for the vertices of \(B\) seeing \(H_i\).
As above, any vertex of \(B\) outside \(S\) sees evenly
many members of \(S\). Thus in a triangle \(S\) has two
or three members. In a square it is an opposite pair,
three members or the full square. The last case is
impossible by the [checkerboard bits](jones-two-negative-minimum.md#planarity-rules-out-the-longer-cycles).
Two adjacent square vertices have two common neighbors,
the members of \(H_i\), and need different bits. But each
has \(2+\chi_i\) common neighbors with \(u_i\), so both
would need the same bit relative to \(u_i\).

### A new leaf in the binary calculation

Choose two vertices of \(S\) as a new pair \(H_p\),
opposite in the square. They form a leaf \(p\) joined
to \(i\) in the enlarged graph. Every other member
of \(B\) sees both members of \(H_p\). Exactly
\(a=|S|-2\) of them also see \(H_i\). Count these as
extra positives on \(ip\). The remaining \(k=|B|-|S|\)
have neighborhood just \(H_p\). They are positive, so
use the **signed length \(b_p=-k\)** in the color formula.
No sign of an actual crossing has changed. In all four
possibilities
\[
            x_p=(2+a+\chi_p+k)/2=2,\qquad
                   \chi_p={\bf1}_{|B|=3}.
\]
The old \(x_j\)'s stay fixed because the two new pair
members move from \(l_i\) into \(2\deg(i)\).
There is still one triangle, the new edge count is
\(m+1\), and the sum of the \(x\)'s is \(m+1\).
We have obtained exactly case 1 of (1).

We verify that the color formula really applies, including
when \(k=0\). Use one member of each pair as \(\alpha_j\)
and the row supported on the two members of \(H_j\)
as \(\beta_j\). If \(k>0\), a positive crossing supplies
\(\beta_p\) directly. If \(k=0\), the component was a
triangle, so \(\beta_p\) is the sum of its two new pair
rows. In both cases the pairing matrix on these rows
has blocks \(G,I;I,0\) with the enlarged \(G\). Indeed
pairing a row with a crossing reads that crossing's
entry in the row, and \(\beta_p\) pairs to zero with
itself by alternation. All remaining rows are in their
span by the displayed neighborhoods. Thus the basis,
inverse matrix and outer product calculation of the
[cycle formula](jones-sparse-cycles.md#summing-out-one-coordinate-per-pair)
hold also for this basis.

For \(k>0\) the auxiliary graph is bipartite as before.
For \(k=0\) use the old \(\beta_j\)'s and one member of
each old pair as part of a crossing basis, completed by
two members of \(B\). The new \(\beta_p\) is a sum of
these last two basis labels. The third member of \(B\)
has label \(\beta_p+\beta_i\), so these two basis labels
and \(\beta_i\) lie on the same side of the bipartition.
Replacing one by their sum is a basis change within one
side. The form still pairs only opposite sides and each
crossing label still uses only one side, as required.

All steps from (2) onward use just this binary description,
the edge parities and the two equations (1). In particular
the sign of \(b_p\) is unrestricted there. The strict fifth
coefficient bound applies, completing the proof without any
restriction on \(J\).

## A sharp example and checks

The fifth order is needed. Take the triangle
\(01,02,12\) with an additional edge \(23\), and start with
the word
\[
            4\,0\,1\,4\,5\,6\,7\,3\,2\,7\,6\,5\,3\,0\,1\,2 .
\]
Keep \(4,5,6,7\) as extra positives. For \(i=0,1,2,3\)
use the [pair replacement](jones-sparse-cycles.md#examples-in-every-order-from-four-on)
with all \(\chi_i=0\) and \(b_i=3,3,9,1\) respectively.
The pair bits in the [plane test](jones-sparse-negative.md#sharpness-and-verification)
can be \(0,0,1,1\) respectively, with opposite bits at
each of the other crossings to those of its neighbors.
This works because the common counts on the pair edges
are odd precisely across \(01,23\), the degrees are even
and all other common counts are even. Thus this is a
classical 28-crossing diagram. Here \(p=3,o=2\) and
\[
                         V(e^h)=1-96h^5+O(h^6).
\]

The [order checker](../scripts/jones-sparse-cycles.py) calls
the [one-triangle calculation](../scripts/jones-sparse-triangle.py)
after erasures. The latter file also checks the series table
by exact rational arithmetic through degree five. It compares
the results with complete binary sums on the example and on
four diagrams covering all extra leaf cases. Each of the
latter has \(V(e^h)=1-138h^5+O(h^6)\). Further tests use
small forms exercising both cases of (1). These extra forms
are algebraic tests with no need for a plane realization.

~~~sh
python3 -S scripts/jones-sparse-triangle.py
python3 -S scripts/jones-sparse-cycles.py --self-test
~~~

[Lean](../Proofs/JonesSparseTriangle.lean) checks the integer
consequences of (1), the row factorization, the implications
of the fourth-order budget and the final strict bound. It
also checks the incidence estimate given the cut conditions,
the length at the new leaf and the return to (1).
The subgraph expansion and the topology remain paper arguments.
