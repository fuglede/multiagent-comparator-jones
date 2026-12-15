# A sharp comparison of the second and third Jones derivatives

Use the normalization
\[
       v_2=-V''(1)/6,\qquad v_3=-V''(1)/3-V'''(1)/9 .
\]
An edge in the interlacement graph means that the visits
to two crossings alternate around the knot.

**Theorem (paper).** In a positive knot diagram let \(c\)
be the number of connected components
of the interlacement graph containing at least one edge.
Then
\[
                             v_3\ge 8v_2-4c .                     \tag{1}
\]
For \(c=1\) there is equality at **every positive integer**
value of \(v_2\). In particular \(v_3\ge 8v_2-4\) for
prime positive knots. Indeed each component with an edge
gives a connected summand with positive \(v_3\), hence a
nontrivial knot. This improves the
[comparison with \(4v_2\)](jones-sparse-negative.md) on large
connected diagrams. For background on comparing these
invariants see [Stoimenow, §7](https://www.numdam.org/item/ASNSP_2003_5_2_2_237_0.pdf#page=34).

**Consequence for Jones detection.** Suppose each negative
crossing interlaces exactly two crossings, both positive,
and the interlacement graph is connected. As in the
[two-derivative calculation](jones-sparse-negative.md),
make a vertex for each distinct pair of positive neighbors,
and join pairs whose members interlace. Let \(\rho\)
be the binary cycle rank of this simple graph \(G\),
and \(t\) its number of triangles. Then
\[
                       v_3\ge 8v_2+4(\rho-t-1).                   \tag{2}
\]
In particular **Jones one requires \(\rho\le t+1\)**,
even when pairs share triangles and there are arbitrarily
many other positive crossings. A [more precise identity](#a-cycle-rank-obstruction)
bounds the possible negative lengths too.

## Plane words and two counts

We use [Fiedler's and Polyak–Viro's formulas](jones-two-negative-minimum.md).
Our diagrams through the proof of (1) are positive. Direct
\(i\to j\) if the overpass of \(j\) occurs between the
overpass and underpass of \(i\) in cyclic order, for each
linked pair. Every vertex is balanced, with equally many
edges each way. With any basepoint, an edge is **mixed**
if the first visits at its ends are one over and one under.
Edges run forward in first-visit order except for mixed
edges, which run backward. Then

* \(2v_2\) counts mixed edges,
* \(v_3\) counts edges, triangles and forks. A fork has
  two edges directed both in or both out at their common
  vertex, with no edge between the other vertices.

In addition \(4\mid v_3\). Indeed if \(V(t)=\sum a_j t^j\)
then \(-9v_3=\sum j^3 a_j\) since \(V'(1)=0\).
For every integer \(j\), \(j^3\equiv\operatorname{Im}
(\mathrm i^j)\pmod 4\). Now \(V(\mathrm i)\) is real by
the [binary Gauss sum](jones-maximal-dimension.md#a-sign-for-a-single-twist-at-the-fourth-root).

Two facts about nonadjacent crossings \(i,j\) will be
useful throughout.

1. At \(i\) the directions to the common neighbors of
   \(i,j\) are evenly divided. Indeed smooth both along
   the orientation and take the two closed curves coming
   from disjoint intervals between the visits to \(i\)
   and to \(j\), respectively. Their mutual crossings are
   exactly the common neighbors, and the algebraic
   intersection on the sphere vanishes. By positivity,
   each curve passes over as often as under among them.
2. At their common neighbors the directions to \(i,j\)
   either agree everywhere or disagree everywhere. For
   a common neighbor its overpass lies in one of the two
   disjoint intervals, its underpass in the other.
   Whether those intervals run from overpass to underpass
   at \(i,j\), or the other way, fixes the comparison.

We also use the [plane word test](jones-two-negative-minimum.md#planarity-rules-out-the-longer-cycles).
For adjacent \(y,z\), the parity of the number of their
common neighbors is \(1+\delta_y+\delta_z\) for suitable
checkerboard bits \(\delta\) on the vertices.

## Removing two crossings at once

Induct on the number of crossings. We may work on a
connected interlacement graph with an edge. Indeed the
counts add, the components give
[connected summands](jones-sparse-negative.md#the-remaining-graphs),
and isolates contribute nothing.

Call two crossings twins if they have the same neighbors
apart from each other. They may or may not be adjacent.
In this case first gather them into an ordinary two-crossing
twist. For nonadjacent twins this is the
[equal-row slide](jones-six-labels.md#compressing-a-projection).
For adjacent twins write the word \(aP bQ aR bS\).
Every other letter has both ends in \(P,R\) or both
in \(Q,S\), by the twin condition. The paths \(P,R\)
from \(a\) to \(b\) make a two-string tangle with crossings
just above and just below it. Indeed their branches are
consecutive at each end, and \(Q,S\) start in the same
complementary face of the part including \(a,b\).
Take a regular neighborhood and fill the other faces.
Slide the top crossing to the bottom by rotating the
tangle about the top-to-bottom axis. This time the two
strands have parallel orientations. In either version
the signs and the word on the other letters are preserved.
The two gathered crossings have the old common neighborhood
since each passage through the twist meets both. This
is an isotopy, so both invariants are preserved.

Now remove the full twist, leaving a positive diagram on
the other crossings. At each common neighbor the two
directions to the twins were opposite, since the two
visits along a strand of a positive twist alternate over
and under. Let \(2h\) be the degree of either twin,
including the possible internal edge. The decrease in
\(v_2\) is \(h\) by starting the word at the twist.
The decrease in \(v_3\) is at least
\[
                          2h(h+1)+4c',                            \tag{3}
\]
where \(c'\) counts remaining components with edges.
In detail, with \(s\) external neighbors and internal
edge bit \(\chi\), the incident edges, triples using
both twins, and same-direction pairs of external neighbors
at the twins contribute
\[
                 2s+\chi+\chi s+(s^2+\chi)/2-s
                  =2h(h+1),\qquad s+\chi=2h .
\]
The remaining terms are the
[variations across each component](jones-sparse-triangle.md#interlacing-positives-outside-the-pairs),
at least four for each component with an edge since
the original graph was connected. That cut argument only
uses opposite directions at common neighbors, balance in
the remaining diagram and plane parity. Thus (1) follows
from induction and \(2h(h+1)-8h+4=2(h-1)(h-2)\ge0\).

Henceforth there are no twins. In particular every degree
is at least four. The neighbors of a vertex of degree two
would be twins, since each nonneighbor sees evenly many
of them.

## Smoothing a minimum-degree crossing

Choose a crossing \(w\) of minimum degree \(2d\). Write
\(K\) for its \(2d\) neighbors and \(J\) for the other
vertices except \(w\). Smoothing \(w\) along the orientation
gives two curves with mutual crossings precisely \(K\).
Taken separately these are positive knot diagrams with
the induced words and directions on \(J\). Use \(v_2(J)\)
and \(v_3(J)\) for their combined counts and \(c'\) for
the number of components with edges in the graph on \(J\).

Read from the overpass at \(w\). The two intervals at \(w\)
give two linear orders of \(K\). Divide \(K\) into plus
and minus according as the first visit is over or under.
These parts have size \(d\) by balance. Two members are
adjacent precisely when their orders agree.

For \(i\in K\) call an incident edge **aligned** if its
direction at \(i\) agrees with the edge to \(w\). Write
\(u_i,v_i\) for the numbers of aligned and opposite edges
from \(i\) to other members of \(K\), and \(p_i,q_i\)
for those from \(i\) to \(J\). If its full degree is
\(2h_i\), then
\[
             p_i=h_i-1-u_i,\quad q_i=h_i-v_i,\quad h_i\ge d .
                                                                    \tag{4}
\]
Each \(j\in J\) sees a subset \(S_j\subseteq K\) with
equally many plus and minus members by fact 1 for \(w,j\).
All its edges to this subset are aligned at their \(K\)
ends, or all opposite, by fact 2. Denote the two multisets
of nonempty subsets by \(P,Q\) respectively, retaining
multiplicities. For a nonedge \(ik\) in \(K\) define
\[
 b_{ik}=1+
 \#\{\text{aligned edges at }i\text{ to common neighbors in }K\}
 -
 \#\{\text{opposite such edges}\}.
\]
Fact 1 at \(i\) now gives
\[
 b_{ik}+\#\{S\in P:i,k\in S\}-\#\{S\in Q:i,k\in S\}=0 .            \tag{5}
\]

### Triples with two vertices in the remaining diagrams

At each \(i\in K\) we count \(\binom{p_i}2+\binom{q_i}2\)
triples from incident edges to \(J\) in the same direction.
These are distinct. We claim the **additional** triples with
one vertex in \(K\) and two in \(J\) number at least \(4c'\).

Fix a component \(B\) of \(J\) containing an edge.
For \(i\in K\) mark \(y\in B\) by \(s(y)=1\) if \(i\to y\),
\(-1\) if \(y\to i\), and zero if unlinked. Let \(S\)
be the nonzero set. The additional number at \(i,B\) is
\[
       F_i(B)=\tfrac12|\partial_B S|+
                    2\#\{y\to z\text{ in }B:s(y)=1,\ s(z)=-1\}.
                                                                    \tag{6}
\]
Indeed an internal edge with opposite marks adds one
triangle. A cut edge \(y\to z\) adds a fork exactly when
\(s(y)-s(z)=-1\). Summing the differences over all edges
gives zero by balance, yielding (6).

If \(S\) is nonempty then \(F_i(B)\ge1\). A proper set
has at least two cut edges. For the entire component the
marks cannot all agree, since starting at the overpass of
\(i\) would make every edge run forward. Both directions
across the sign cut then occur. Moreover \(\sum_i F_i(B)\)
is even. Modulo two the sum of the half-cut sizes equals
the sum over \(yz\in E(B)\) of the number of their common
neighbors in \(K\). Indeed the degree terms in
\(|\partial_B S|/2=\sum_{y\in S}\deg_B(y)/2-|E(B[S])|\)
sum to even numbers since each \(y\) sees evenly many
members of \(K\). Compare the checkerboard bits before
and after smoothing and separating. The parity on each
edge is a sum of the bit changes at its ends. Their sum
is zero since \(B\) has even degrees.

At least two members of \(K\) meet \(B\) by connectivity
and parity. Three or more suffice by evenness. With just
two, they have identical neighborhoods in \(B\), with
opposite directions at each common neighbor by fact 1
at the neighbor for the nonedge to \(w\). Their combined
additional count is exactly the variation of the first
mark along the edges of \(B\). The
[cut proof](jones-sparse-triangle.md#interlacing-positives-outside-the-pairs)
again gives at least four. In that proof a vertex of
\(B\) outside the marked subset sees no member of \(K\),
so the plane parity argument still applies. This proves
the claim.

### The remaining local inequality

Put \(M,U\) equal to the numbers of mixed and unmixed
edges in \(K\), and \(T\) equal to the number of its
triangles and forks. For \(j\in J\) let \(t_j=|S_j|/2\),
and let \(M(S_j)\) count its internal mixed edges.
The number of triples with \(j\) and two members of \(K\)
is
\[
            T_j=t_j(t_j-1)+M(S_j)+f_j .
\]
Here \(f_j\) counts edges from \(i\in S_j\) to \(K\setminus S_j\)
whose directions at \(i\) match the one to \(j\). Indeed
all members of a single part of \(S_j\) have like directions
at \(j\). This gives the first term. Other contributing
triples use either a mixed edge inside \(S_j\) or a fork
at a vertex in \(S_j\). Define the nonnegative integer
\[
       e_j=2T_j-\sum_{i\in S_j}
                   \begin{cases}u_i&S_j\text{ from }P,\\
                                 v_i&S_j\text{ from }Q.\end{cases}
\]
The subtracted number counts pairs of edges in the same
direction at their \(K\) vertex, at most twice per triple.
Use \(e_j=0\) for the empty neighborhood.

Set \(D=v_3-8v_2\) and \(D(J)=v_3(J)-8v_2(J)\). We have
the exact formula
\[
\begin{split}
 2\left(D-D(J)-\sum_{B,i}F_i(B)\right)
       &=B_0+\sum_{i\in K}\left[p_i(h_i-2)+q_i(h_i-3)\right]
                    +\sum_{j\in J}e_j,\\
 B_0&=2d(d-3)+2U-4M+2T.                                         \tag{7}
\end{split}
\]
The sum over \(B\) uses components with edges. To check
the formula, the mixed count increases from \(J\) by
\(d+M+\sum_j t_j\). Triples on \(w\) and two members of
\(K\) number \(d(d-1)+M\). Thus the terms on \(w,K\)
alone give \(B_0\) after doubling.

Between \(K\) and \(J\) there are \(2\sum t_j\) edges.
In \(D\) the mixed correction on these edges is
\(-4\sum t_j\), giving net \(-\sum_i(p_i+q_i)\).
The forks \(w,i,j\) at \(i\in K\) contribute \(\sum_i p_i\).
Add the two binomials at \(i\) with both ends in \(J\),
and account for \(2T_j\) via the formula for \(e_j\).
The result at \(i\) after doubling is exactly
\[
  -2q_i+p_i(p_i-1)+q_i(q_i-1)+u_ip_i+v_iq_i
                   =p_i(h_i-2)+q_i(h_i-3).
\]
This proves (7).

Let \(m_i\) be the number of mixed edges at \(i\) inside
\(K\). As in the
[two-negative bound](jones-two-negative-minimum.md#how-a-negative-crossing-uses-positive-edges),
\[
      T\ge\sum_i\binom{m_i}2\ge 2M-2d,\qquad
                  B_0\ge 2d(d-5)+2U .                            \tag{8}
\]
Indeed two incident mixed edges that fail to give a fork
or triangle would have to be directed one in and one out.
Both run backward in the first order. Their three vertices
would then occur in the same order on both sides of \(w\),
giving a triangle after all. No triangle has three mixed
edges, so there is no duplication.

We show the right side of (7) is **strictly greater
than \(-16\)**. This suffices since the induction hypothesis
gives \(D(J)\ge-4c'\), the sum in (6) contributes at least
\(4c'\), and \(D\) is a multiple of four. For \(d\ge3\)
the terms outside \(B_0\) on the right of (7) are nonnegative,
and \(2d(d-5)\ge-12\). This leaves \(d=2\).

### The four neighbors

The two parts of \(K\) now have size two each, and
\(U\in\{0,1,2\}\). By (4),
\[
       p_i(h_i-2)+q_i(h_i-3)\ \ge\ -2+\min(v_i,2).
\]
Indeed for \(h_i=2\) the expression is \(-q_i=v_i-2\),
and for larger \(h_i\) it is nonnegative. By (8) we
therefore need
\[
              2U+\sum_i\min(v_i,2)+\sum_j e_j>4 .                \tag{9}
\]

Suppose first some \(S_j=K\). The definition gives
\(e_j\ge4-U\), since \(2T_j=4+2M\), and the number
subtracted is at most \(U+2M\). Indeed an unmixed edge
aligns at exactly one end, a mixed edge at both or neither.
Thus (9) holds unless \(U=0\) and every \(v_i=0\).
If this full set is from \(Q\), (7) gains \(4+2M\)
from \(e_j\). For \(M=0\) the estimate on \(B_0\) in
(8) is already strict. If the set is from \(P\), then
\(p_i\ge1\) for all four vertices. For equality in the
lower bound used in (9) they all need \(h_i=2\), so
\(u_i=0\) for all \(i\) by (4). Again \(M=0\) and (8)
is strict. This proves the required strict inequality
in (7) even when (9) itself is an equality.

Now suppose there is no full set. If \(U=2\), each
unmixed edge is opposite at one end, giving (9).
Otherwise take a nonadjacent pair in the same part. It has
no common neighbor in \(J\), as a balanced subset containing
both its members would be full. It has \(w\) in common and so
exactly one further common neighbor, in the other part,
by evenness. At each end of the nonadjacent pair the
edge to that further neighbor is opposite by fact 1.
Both mixed edges are therefore opposite at both ends.
This gives \(\sum_i\min(v_i,2)\ge4\), enough for
\(U=1\). If \(U=0\), apply the same argument to the
nonadjacent pair in the other part too. At least three
distinct mixed edges are then opposite at both ends.
No \(v_i\) exceeds two, so the sum is at least six.
This proves (9) and finishes the induction.

## Equality examples

For \(r\ge2\) take a path on \(r\) vertices. Replace each
vertex by two nonadjacent twins and each edge by all four
edges between the pairs. To realize the graph, begin with
0, append \(i,i-1\) for \(1\le i<r\) in order, and
append \(r-1\). This is a word for the path. Replace each
first visit by the two twins, and each second visit by them
in reverse order. All degrees and common neighbor counts
are even. Assign the checkerboard bits alternately by path
vertex, using the same bit on twins. The
[idempotence test and surface construction](jones-sparse-negative.md#sharpness-and-verification)
give a plane realization, and we take every crossing positive.

Each consecutive pair of visits to twins uses opposite
first-visit types, since the bits agree and the positions
differ by one. Thus \(2v_2=2(r-1)\). There are \(4(r-1)\)
edges and no triangles. Each of the \(2(r-2)\) internal
vertices of degree four centers two forks, and no other
fork occurs. Hence \(v_3=4(r-1)+4(r-2)=8v_2-4\).
Connected sums give the corresponding examples for (1).

## A cycle rank obstruction

Return to diagrams where every negative crossing meets
exactly two positives and no negatives. We may suppose
there is at least one negative. Use \(n,m\) for the
vertex and edge counts of \(G\), and \(g_0\) for its
number of connected components, including isolated vertices.
Thus \(\rho=m-n+g_0\).

Here \(J\) denotes the positives outside all the pairs,
as in the [exact count of missed triples](jones-sparse-triangle.md#interlacing-positives-outside-the-pairs).
This word comes from a collection of positive diagrams.
Indeed smooth one negative of each class and take the
two curves separately, just as above. This removes its
pair of neighbors, and all other negatives of that class
are now isolated and can be removed. Other negative classes
and their pairs survive together in their respective
components. The induced word and the directions among its
edges are unchanged at each step. Thus (1) applies to \(J\).

Let \(b_i\) be the negative multiplicity at pair \(i\),
\(\chi_i\) the bit for its internal edge and \(l_i\)
the number of vertices of \(J\) seeing it. Put
\[
           x_i=(2\deg_G(i)+l_i+\chi_i-b_i)/2\in\mathbb Z .
\]
Let \(N\) count, for each vertex of \(J\), the nonedges
of \(G\) among the pairs it sees, summed with multiplicity.
Write \(c_J\) for the number of components with edges in
\(J\), and \(L\) for the sum of the variations \(L_i(B)\)
in the exact count. Let \(a\) count incidences of pairs
with components of \(J\) having edges, so \(L\ge4a\).
Subtracting four times the \(v_2\) identity from the
\(v_3-4v_2\) identity in that count gives
\[
\begin{split}
 v_3-8v_2-4(\rho-t-1)
   ={}&\big(v_3(J)-8v_2(J)+4c_J\big)
              +2\sum_i(x_i-1)(x_i-2)\\
     &+(L-4a)+4\big(a-c_J+N/2-(g_0-1)\big).                     \tag{10}
\end{split}
\]

All four terms are nonnegative. For the last one, view
the components of \(G\) as separate vertices. A component
of \(J\) with edges meeting \(k\) pairs can connect at most
\(k\) of these vertices, using at most \(k-1\) links.
These links cost at most \(a-c_J\) in all. For the isolated
vertices of \(J\), join two components of \(G\) whenever
a pair in one and a pair in the other share such a neighbor.
Each distinct pair of pairs used this way contributes at
least two to \(N\). Indeed any members of two nonadjacent
pairs have evenly many common neighbors, and those outside
\(J\) occur in whole pairs. The second common neighbor in
\(J\) need not itself be isolated. Thus we used at most
\(N/2\) more links. The graph so obtained is connected
because the full interlacement graph is connected, proving
the last bound and (2).

In particular for \(V=1\),
\[
          \rho+\sum_i\frac{(x_i-1)(x_i-2)}2\ \le\ t+1.          \tag{11}
\]
If the triangles are independent in the binary cycle space
(for instance if they share no edges), then \(\rho\ge t\).
All \(x_i\) must then be one or two, except possibly one
zero or three. At \(\rho=t+1\) even that exception is
impossible. The identity gives the same restriction on
every reduced connected summand, by Jones multiplicativity.
For \(t\ge1\) edge-disjoint triangles, the
[fourth and fifth coefficients](jones-many-triangles.md)
exclude this upper rank when \(G\) is connected and
the components of \(J\) have size at most four on a
reduced connected summand.

## Checks

The proof uses no enumeration. The
[smoothing checker](../scripts/jones-positive-comparison.py)
reports the terms of (7) for a minimum-degree crossing in
each component. On the fixed self-test diagrams it verifies
(7) at every crossing and compares the Gauss counts with
Jones polynomials from the binary formula or the braid trace.
The [mixed-sign checker](../scripts/jones-sparse-negative.py)
also verifies (10), summing over connected components.

~~~sh
python3 -S scripts/jones-positive-comparison.py --self-test
python3 -S scripts/jones-positive-comparison.py 2 1 1 1 1 1
python3 -S scripts/jones-sparse-negative.py --self-test
~~~

[Lean](../Proofs/JonesPositiveComparison.lean) checks the
cubic residue, local counting identities and inequalities,
the final induction step and the cycle rank bound from (10).
The diagram reductions and the combinatorial proof of the
counts are on paper.
