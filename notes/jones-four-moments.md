# Four Jones moments from an even interlacement graph

Start with the [erased diagram](jones-seifert-flow.md#simplifying-the-actual-knot)
of a knot and suppose it is nonempty with all nonzero label
totals even. Use the interlacement graph on one representative
per class. Each vertex \(v\) has weight \(n_v\), **half**
its signed total. The graph is bipartite, with parts \(L,R\).
Write
\[
           s_v=\sum_{w\sim v}n_w,\qquad
           p_{ik}=\sum_{j\sim i,\ j\sim k} n_j .
\]
When all \(n_i>0\) on \(L\), the number \(s_j\) on \(R\)
is the length of a path in a tree with edge lengths \(n_i\).
This follows from the [checkerboard construction](jones-common-divisor.md#the-tree-and-its-paths).
Either side can play the role of the tree edges.

**Detection theorem (paper).** Work on any one connected
component. Allow mirroring and interchanging the sides.
Suppose \(n_i>0\) on \(L\). Each of the following suffices
for \(V_K\ne1\).

* Every path of negative weight on \(R\) is at most as long
  as every path of positive weight on \(R\).
* \(s_i=0\) for every \(i\in L\), and there is a closed
  interval containing all positive path lengths with no
  negative path length in its interior. Here positive and
  negative refer to the **signs of the columns**, with all
  lengths measured on the positive tree. A point interval
  is allowed. In particular at most two different lengths
  suffice under the row sum condition.

There is no restriction on overlapping circuits. In particular
**constant path length** gives detection regardless of the signs
on \(R\), even with gcd two. We also obtain tests with mixed
signs on both sides, including a [four-cycle test](#zero-neighbor-sums-on-both-sides).

## Formulas for the moments

Let \(M_k=\sum_e e^k [t^e]V_K\), the \(k\)-th derivative
of \(V_K(e^z)\) at zero. Sum over the whole graph for \(V_K\)
or separately on a component for its factor. In the following
edge sums, use \(i\in L,\ j\in R,\ i\sim j\). Put
\[
 \begin{aligned}
 T &=\sum_{ij} n_i n_j, &
 S &=\sum_{ij} n_i n_j (s_i+s_j),\\
 R_4&=\sum_{ij} n_i n_j(s_i^2+6s_i s_j+s_j^2),&
 U &=\sum_{i,k\in L}n_i n_k p_{ik}^2 .
 \end{aligned}
\]
The last sum uses ordered pairs, including the diagonal.
Then
\[
 \boxed{\quad M_1=0,\qquad M_2=-6T,\qquad M_3=-18S,\qquad
        M_4=-48R_4+108(U+T^2)-6T .\quad}                       \tag{1}
\]
In particular Jones one requires, **in every component**,
\[
                     T=S=0,\qquad 4R_4=9U .                    \tag{2}
\]
These formulas require only neighbor sums and pairwise
intersections. They also show that \(U\) is unchanged by
exchanging the two sides, as is clear by expanding the square.

Indeed in the [tree rank formula](jones-common-divisor.md#a-polynomial-with-many-prescribed-roots)
ranks add over components. The factors are Laurent polynomials
and are one to first order at \(t=1\). If the product is one,
each is a unit with this value and derivative and hence one.

## Proof by repeating vertices

Put \(q=1/(2+t+t^{-1})\). For the moment treat \(q\) and
the variables \(y_v\) as independent. Write \(\rho(B)\)
for the binary rank of the rectangular adjacency matrix on
\(B\cap L,B\cap R\). The rank formula is
\[
       Z=\sum_{B} q^{\rho(B)}
                   \prod_{v\in B}(1-y_v)\prod_{v\notin B}y_v ,
           \qquad y_v=e^{2n_v z},\quad t=e^z .
\]
For a nonempty list \(A\) of vertices, make a graph on its
positions by copying the adjacencies, even when a vertex is
repeated. Define
\[
 c_q(A)=\sum_{B\subseteq A}(-1)^{|B|}
                   \frac{q^{\rho(B)}-1}{q-1}.                  \tag{3}
\]
The subsets here are of positions. For fixed \(q\) we have
the **all-orders identity**
\[
 [z^k]\frac{Z-1}{q-1}
       =\frac{2^k}{k!}\sum_{A\in (L\cup R)^k} c_q(A)
                                  \prod_{v\in A} n_v,\quad k>0. \tag{4}
\]
To see this assign each of \(k\) independent variables \(z_a\)
to every vertex, replacing \(z\) by their sum. The squarefree
coefficient is \(k!\) times the desired coefficient. At each
vertex make \(k\) copies with weights \(e^{2n_v z_a}\).
Selecting one or more copies has the same rank effect as
selecting the original vertex. Their total selected weight
is one minus the product of their \(y\)'s, so this preserves
the expression. Each \(z_a\) is taken from just one copy in
the squarefree coefficient. At all other copies putting
\(y=1\) forces nonselection. A selected contributing copy
has a minus sign, giving (3) and (4) after subtracting the
identical expression with every rank factor set to one.

An isolated position makes (3) zero. For a star on two or
more vertices the result is one. Indeed rank one requires the
center and a nonempty set of leaves. This takes care of all
lists through order three and the lists split \(1+3\) or
\(3+1\) at order four. Only the \(2+2\) case needs more work.
At order four it suffices to set \(q=1/4\) there.

| Support on two rows and two columns | \(c_{1/4}\) |
| --- | ---: |
| An isolate | \(0\) |
| Two disjoint edges | \(-3/4\) |
| Three edges | \(1/4\) |
| All four edges | \(1\) |

Indeed each edge contributes one, each triple containing
an edge contributes minus one, and the full rectangle
contributes \(0,1,5/4\) according as its rank is \(0,1,2\).
Equivalently the answer is the number of three-edge paths
minus \(3/4\) times the number of perfect matchings and
minus \(3/2\) if all four edges are present.

Sum these terms over ordered rows and ordered columns, with
weight the product of the four vertex weights. Put
\[
     E=\sum_{ij} n_i n_j s_i s_j,\qquad
     A_4=\sum_v n_v s_v^3=R_4-6E .
\]
There are four choices of the central edge of a path, giving
\(4E\) in total. The two matchings give \(2T^2\), and full
rectangles give \(U\). Thus the weighted \(2+2\) sum for
one placement of the parts is \(4E-3(T^2+U)/2\).
There are six such placements and four placements of the
center of a star, the latter giving \(4A_4\) in total.
Including the factor \(16/24\) in (4), we obtain
\[
  \frac{Z-1}{q-1}
     =4Tz^2+4Sz^3+
          \left(\frac83R_4-6(T^2+U)\right)z^4+O(z^5).
\]
Here substitution of \(q=q(z)\) is valid since the lower
orders are independent of \(q\). Multiply by
\(q-1=-3/4-z^2/16+O(z^4)\) and take derivatives to get (1).

## Why path lengths suffice

If \(n_i>0\) on \(L\), then \(U>0\). Choose a column with a
maximal path under inclusion and take its first and last tree
edges \(i,k\), allowing equality. Every path containing both
contains the original path. There are no duplicate columns,
so \(p_{ik}\) is just this column's nonzero weight. This is
the [strict second trace argument](jones-common-divisor.md#the-traces-and-the-one-sign-theorem)
in unsigned coordinates.

Assume (2) and put \(d_j=s_j>0\) on \(R\). For any real \(c\)
we have
\[
  0=T=\sum_{j\in R} n_j d_j,\qquad
  0=S-cT=\sum_{i\in L}n_i s_i^2+
                 \sum_{j\in R}n_j d_j(d_j-c).                  \tag{5}
\]
In the first case of the theorem both signs must occur by
the first equality. Choose \(c\) separating the negative
paths below from the positive paths above. Both sums on the
right are termwise nonnegative. They must vanish, giving
\(s_i=0\) on \(L\) and \(d_j=c\) on \(R\).

In the second case, including the outcome just obtained,
take the specified interval \([a,b]\). Now (5) gives zero
first and second signed moments of the \(d_j\). Therefore
\[
  R_4=\sum_j n_j d_j^3
     =\sum_j n_j d_j(d_j-a)(d_j-b)\le0 .
\]
This contradicts (2). In fact if the first three Jones
moments vanish in this case, the fourth is at least \(108U>0\).
For a point interval, the product vanishes on the positive
columns and is a square times \(n_jd_j\) elsewhere.

## Zero neighbor sums on both sides

Suppose \(s_v=0\) at **every** vertex of a component. This
requires both signs on each side. Call a four-cycle positive
if the product of its four vertex weights is positive. Then
\[
           M_4=108\left(4\sum_{C:\,|C|=4}\prod_{v\in C}n_v
                         -\sum_{ij}n_i^2 n_j^2\right),           \tag{6}
\]
and all lower moments of positive order vanish.

Indeed \(T=S=R_4=0\). Expand \(U\) as a sum over two rows
and two columns. The terms with equal rows sum to zero
by the row condition. Those with equal columns sum to
zero by the column condition. Their intersection contributes
the edge sum and must be subtracted once. The remaining
terms give four copies per four-cycle. This proves (6).

**Mixed-sign criterion.** Suppose no two positive four-cycles
share an edge. Then \(M_4\le0\), strictly unless all edges
belong to positive four-cycles, there are no negative four-cycles
and opposite vertices of each square have equal absolute weights.
In particular a component with no four-cycles suffices for
detection. For the inequality, on a positive square the sum of
the four squared edge products dominates four times the vertex
product by arithmetic-geometric mean. Equality requires all
four absolute edge products equal. Use edge-disjointness to
sum this bound in (6).

There is a detection theorem even allowing equality. Suppose
in addition every positive square has **two adjacent vertices
of degree two** in the component. Then \(V_K\ne1\). Indeed
at equality each square has one degree-two vertex in each
part. It cannot have both vertices of a part of degree two,
since they would have identical neighborhoods. The degree-two
vertices have weights opposite to the other vertices of
their respective parts by the neighbor sum at their adjacent
degree-two partner.

Keep the edge between the two higher-degree vertices in
each square. The resulting graph on the higher-degree
vertices is simple and has minimum degree at least two,
since each degree is halved. This is precisely the
[square construction](jones-square-detours.md) in reverse.
Its determinant bound (1) excludes Jones one. For a cycle
of length six or more in that construction the fourth
moment vanishes, so this last step is essential for the
criterion.

## Overlapping cycles and a strictly fourth-order example

Take a polygon with a simple set of noncrossing edges including
its boundary. Give every vertex weight \(a>0\) and each edge
a nonzero integer weight \(b_e\). Use their incidence graph
as the bipartite graph. To realize it, take a short arc of
a circle for each polygon vertex. Mark a chord spanning each
arc on the inside. On the outside draw the polygon edges
as chords between the corresponding arcs, separating their
endpoints in the order that avoids crossings. A vertex chord
alternates precisely with its incident edge chords. Use the
[even twist construction](jones-common-divisor.md#a-determinant-one-family)
of signed lengths \(2a,2b_e\) at these chords. There are no
duplicate rows or columns. This gives a knot with exactly the
specified weighted interlacement graph.

Every column length is \(2a\). Hence the theorem applies.
If the weights on edges at each vertex sum to zero, then
\(T=S=R_4=0\) and \(U=2a^2\sum_e b_e^2\), giving
\[
             V_K(e^z)=1+9a^2\left(\sum_e b_e^2\right)z^4
                         +O(z^5).
\]
For example, join two squares along one edge. Around the
hexagon use weights \(1,-1,1,1,-1,1\) and give the diagonal
between vertices zero and three weight \(-2\). The two
square circuits share the diagonal. The fourth moment is
\(2160a^2\). More generally quadrangulate any even polygon,
alternating \(1,-1\) on the four edges of each face and
choosing the signs to agree along shared edges. This is
possible by walking along the tree dual to the subdivision.
Add the face weights. At each vertex each incident face
contributes zero in total, and no edge weight vanishes.

## Checks

The [checker](../scripts/jones-four-moments.py) computes (1),
tests (2) component by component and recognizes the square
construction for the determinant bound. It compares with direct
binary state sums, including mixed signs, a full rectangle,
the joined squares and a connected sum. It also checks two
four-cycles with a common vertex in the square construction,
including cancellation of their contributions in (6).

~~~sh
python3 -S scripts/jones-four-moments.py --self-test
python3 -S scripts/jones-four-moments.py 3 1 -2 1 -2
~~~

[Lean](../Proofs/JonesFourMoments.lean) checks the identity
on all sixteen two-by-two supports, the Taylor coefficient
arithmetic and two inequalities used for detection. The
graph interpretation, (4) and its summation are on paper.
