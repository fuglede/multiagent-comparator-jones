# The minimum of the third Jones invariant with two negative crossings

**Theorem (paper).** Fix an even number \(p\ge4\). Among all
classical knot diagrams with \(p\) positive crossings and two
negative crossings,
\[
                 \min v_3 = p-\frac{p^2}{2},\qquad
       v_3=-\frac13 V''(1)-\frac19 V'''(1).                       \tag{1}
\]
The minimizing diagrams are exactly the pretzel diagrams
\[
           (a_1,\ldots,a_k,2),\qquad a_i\in\{1,3\},\qquad
                             \sum a_i=p,
\]
with the odd boxes positive and the final two crossings
negative. We allow a change of viewing side of the sphere.
In particular the minimum is strictly negative. Every one
of these knots requires at least two negative crossings.

This answers [Stoimenow's Conjecture 7.1, p. 252](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2FB9056DD0A0F15F0A69F6EFBDF8BBBA/S0010437X03000174a.pdf/gauss-diagram-sums-on-almost-positive-knots.pdf#page=25)
in the sense of minimizing over diagrams with two negative
crossings. The assertion also holds if one restricts to
knots whose minimum number of negative crossings is two,
as in Definition 7.1 there. The bound assumes neither
minimality of the diagram nor primeness of the knot.
It gives \(-4\) for the two six-crossing examples in that
paper. We discuss the smaller crossing numbers below.
No priority claim is intended.

The argument bounds separate terms in the third Jones
derivative. It uses no knot tables. In particular it does
not rely on the [canonical genus theorem](jones-genus-two-cover.md)
or assume that a trivial Jones polynomial detects the unknot.

## A directed graph and a count of positive triples

Take the interlacement graph of the Gauss word. Direct an
edge \(i\to j\) if the overpass at \(j\) is on the oriented
arc from the overpass at \(i\) to the underpass at \(i\).
Exactly one direction holds. At each vertex the sum of
the signs of the outgoing neighbors equals that of the
incoming neighbors. Indeed smooth the vertex along the
orientation. The two components have equal signed counts
of their mutual crossings with either component on top,
by zero algebraic intersection of the projected closed
curves. In particular every degree is even.

A **fork** is an induced path of two edges, both directed
into the middle or both directed out. Use Fiedler's formula
as in [Stoimenow, equation (1)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2FB9056DD0A0F15F0A69F6EFBDF8BBBA/S0010437X03000174a.pdf/gauss-diagram-sums-on-almost-positive-knots.pdf#page=4).
For each triangle or fork add the product of its three signs,
and for each edge add half the sum of its endpoint signs.
The result is \(v_3\). For the path configuration the two
unlinked arrows must point the same way across the middle
chord, exactly the fork condition. Reversing all arrow
conventions leaves the test unchanged.

Denote the negative crossings by \(x,y\), and the graph on
the positive ones by \(P\). Let \(E\) count its edges and
\(T\) its triangles and forks together. Then
\[
                              E-T\le p .                         \tag{2}
\]
Indeed \(T\ge\sum_{i\in P}\binom{d^+_i}{2}\), using outdegrees
in \(P\). Each pair of outgoing neighbors gives a fork
or a triangle with a unique source. Use
\(j-\binom j2\le1\) and sum. The incoming version holds
too. **Equality** requires every indegree and outdegree in
\(P\) to be one or two, with no forks and no directed
triangles, by equality in both counts. In particular for
\(p=4\) equality forces a directed four-cycle with no
diagonals. There is a directed cycle by positive outdegrees,
and any diagonal would create a directed triangle.

## How a negative crossing uses positive edges

For \(z=x,y\) let \(N_z\subseteq P\) be its positive
neighbors, of which \(o_z\) are outgoing at \(z\) and
\(i_z\) incoming. Put
\[
                   L_z=\binom{o_z}{2}+\binom{i_z}{2}.
\]
This counts triples contributing \(-1\) with both positives
on the same side of \(z\)'s directed partition, whether
their ends are joined or not. All further triples contributing
\(-1\) with negative vertex \(z\) are indexed by a set
\(C_z\) of edges of \(P\), of two kinds.

1. Both ends are in \(N_z\), one incoming and one outgoing.
   This gives a triangle.
2. Just one end belongs to \(N_z\), and there the edge
   and the edge to \(z\) make a fork.

Let \(R=C_x\cap C_y\), let \(U\) count the positive edges
in neither set, and let \(H\) count contributing triples
containing both negatives. Write \(r=1\) if \(x,y\)
are linked, zero otherwise. The positive edges contribute
\(E\), cancelling one charge per edge covered by \(C_x,C_y\).
Thus
\[
 \begin{split}
 v_3 &= T+U-|R|-r+H-L_x-L_y,\\
 v_3-(p-p^2/2)&=\delta_x+\delta_y+H-r+U+T-|R|,\\
 \delta_z&=n(n-1)-L_z,\qquad n=p/2 .                            \tag{3}
 \end{split}
\]
In particular \(|R|-T\le p\) by (2).

**A sharper count when \(x\) meets all positives.**
Then \(R\) is bipartite, crossing between the two directions
at \(x\). Write \(d_i\) for degree in \(R\). We have
\[
          T\ge\sum_{i\in P}\binom{d_i}{2},\qquad
                         |R|-T\le p/2.                           \tag{4}
\]
All positive chords have one endpoint on each side of
\(x\). Read the two orders around the Gauss circle starting
at the overpass of \(x\). Two positives are linked just when
their relative orders agree. On an edge of \(R\) exactly
one of its two first endpoints is an overpass. Consequently
all edges of \(R\) run backwards in the first order.
If two such edges meet and fail to form a fork because
one goes in and the other out, their three vertices occur
in the same order on both sides. They give a triangle.
Thus every incident pair counts toward \(T\), with no
duplication since \(R\) has no triangle. The second bound
uses \(d/2-\binom d2\le1/2\), with equality only at \(d=1\).

## Strict inequality unless the two negative chords meet exactly the positives

First take \(r=0\). Then \(o_z=i_z=k_z\le n\) by signed
balance, so
\[
           \delta_z=n(n-1)-k_z(k_z-1)\ge p-2
                            \quad\text{if }k_z<n .               \tag{5}
\]
If both miss a positive crossing, the total deficit is at
least \(2p-4\), strictly beating (2) when \(p>4\).
If just one misses, use \(p-2>p/2\) in (4) when \(p>4\).
Both yield strict inequality in (1).

Now take \(r=1\). The two numbers \(o_z,i_z\) differ
by one, so they are \(k_z,k_z-1\) in some order,
\(1\le k_z\le n\). For \(n\ge3\),
\[
 \delta_z=n(n-1)-(k_z-1)^2
    =(n-1)+(n-k_z)(n+k_z-2)\ge n-1+2(n-k_z).
\]
Also \(H\ge 2k_x+2k_y-2-p\), by counting shared positive
neighbors, each giving a triangle. Thus
\(\delta_x+\delta_y+H-r\ge2p-5>p\) for \(p\ge6\).
This exhausts the strict cases for \(p\ge6\).

### The four positive vertices

Here \(p=4\). We keep the same notation and only discuss
the cases needing strict inequality.

**Unlinked negatives, neither meeting all positives.**
Both deficits are two. Equality would require \(P\) to be
a directed four-cycle by (2), and every edge to lie in
both \(C_z\). Yet \(x\) has at most two positive neighbors.
To cover all edges these must be opposite on the cycle,
so at each of them both cycle edges must make forks with
the edge to \(x\). One runs in and one out, impossible.

**Unlinked negatives, just \(x\) meeting all positives.**
The deficit of \(y\) is two. By (4), equality would require
\(R\) to be a perfect matching, \(T=H=0\). The two edges
have to meet \(N_y\), so \(|N_y|=2\) and each edge runs
between \(N_y\) and its complement. Take such an edge \(ij\)
with \(i\in N_y\). At \(j\), degree in \(P\) is odd by
even total degree. It is one since degree three would give
a fork or triangle. Thus \(ji\) and \(jx\) have the same
direction at \(j\) by signed balance. Since \(ij\in C_x\),
the two edges from \(x\) to \(i,j\) have opposite directions
at \(x\). So \(ij\) and \(ix\) have the same direction at
\(i\). But \(ix\) and \(iy\) have opposite directions there
since \(H=0\). This contradicts \(ij\in C_y\).

**Linked negatives.** A negative with one positive neighbor
has deficit two. All its covered edges form forks there
with the negative edge. Any pair of these covered edges
thus gives a fork or triangle in \(P\). Consequently
\(|R|-T\le |R|-\binom{|R|}2\le1\), whereas
\(\delta_x+\delta_y-r\ge2\).

It remains that both have three positive neighbors, with
deficit one each. If \(H\ge3\), equality would require
the directed four-cycle and full coverage as before. Every
positive vertex has even degree in \(P\), so \(x,y\)
miss the same vertex \(u\). Its two neighbors must lie
on opposite sides at \(x\) since the edges at \(u\) form
forks with the corresponding edges to \(x\) at those
neighbors. But both neighbors are joined to the fourth
vertex by edges of \(C_x\) inside \(N_x\). They must
therefore lie on the same side, a contradiction.

Finally \(H=2\) requires distinct omissions. Say \(x\to y\).
Write \(u\) for the neighbor exclusive to \(x\) and \(v\)
for the one exclusive to \(y\). There are two shared
neighbors \(s,t\). Both shared triangles have been counted,
so the exclusive edges cannot make forks with \(xy\).
Signed balance now gives
\[
             u\to x,\qquad y\to v,\qquad
             x\to s\to y,\qquad x\to t\to y .
\]
Thus \(st\notin R\). The only possible edges of \(R\)
other than \(uv\) run from \(s,t\) to \(u\) or from
\(v\) to \(s,t\), by the required forks at the shared
vertices. Inside \(P\), \(u\) has one more outgoing
than incoming edge, and \(v\) one more incoming than
outgoing. Hence at most one edge of each of these two
kinds occurs. This gives \(|R|\le3\), with equality
requiring degree three at \(u\) and \(v\), hence \(T>0\).
So \(|R|-T<3=\delta_x+\delta_y+H-r\), as needed.

## The equality calculation

Suppose \(x,y\) are unlinked and both meet every positive
chord. The Gauss word, read cyclically, is
\[
                             x\,A\,x\,y\,B\,y ,
\]
where \(A,B\) each list every positive name once. Indeed
the intervals inside the two nonalternating pairs must
each contain an end of every positive chord. The two
partitions of the positive chords according to direction
at \(x,y\) agree up to exchange. Thus \(C_x=C_y=R\)
and \(U=E-|R|\). Every positive vertex has even degree
in \(P\).

The deficits vanish. Combining (3) and (4) gives
\[
 \begin{split}
 v_3-(p-p^2/2)
  &\ge H+U+\tfrac12\sum_i d_i(d_i-2)\\
  &\ge H+\tfrac12\sum_i
                 \big(d_i(d_i-2)+[d_i\text{ odd}]\big)\ \ge0.    \tag{6}
 \end{split}
\]
Indeed each odd degree in \(R\) needs an incident edge
outside it, and each summand in the last sum is nonnegative.
At equality \(d_i\) is zero, one or two. The edges outside
\(R\) form a matching on the vertices of degree one, using
every such vertex. Consequently \(P\) is a union of
isolated vertices and cycles.

### Planarity rules out the longer cycles

Here is a short derivation of the plane Gauss word test
we need. Write \(A_0\) for the full interlacement matrix
over the binary field. For a state of smoothings write
\(\Delta\) for the diagonal matrix indicating use of the
other smoothing in place of the oriented one. The number
of state circles is \(1+\operatorname{nullity}(A_0+\Delta)\).
To see this assign a bit to each arc, constant through
smoothings. At either visit to \(i\) the bit changes
by the same amount \(z_i\) when following the original
knot. An initial bit and the \(z_i\)'s prescribe all bits.
Across the interval strictly between the two visits the
change is \((A_0z)_i\), since visits in pairs cancel.
The oriented smoothing requires zero change there, and
the other smoothing requires change \(z_i\). This gives
the stated count by dimension.

Take the two checkerboard states. Together they have
\(p+4\) circles, the face count of the connected plane
projection. Thus \(B=A_0+\Delta\) for the black state
and \(B+I\) have complementary kernels, so \(B^2=B\).
It follows that nonneighbors have an even number of common
neighbors. Adjacent \(i,j\) with an even number of common
neighbors have \(\Delta_i\ne\Delta_j\).

In a cycle of length at least five in \(P\), two vertices
at distance two would have exactly three common neighbors,
including \(x,y\). In a four-cycle, an edge and its two
edges to \(x\) form a triangle all of whose pairs have
exactly two common neighbors. Their three diagonal bits
would have to be pairwise distinct. Both cases are impossible.

### Recognizing the pretzels and checking attainment

It remains that \(P\) consists of triangles and singletons.
Two positive chords are linked just when their orders in
\(A,B\) agree. Each triangle therefore occurs as a consecutive
block. A different name between two of its members in \(A\)
would have to reverse its order with **both** in \(B\),
contradicting their agreement. The same holds in \(B\).
Thus the two lists consist of the same blocks in reverse
block order, each block internally in the same order.

This is the Gauss word of the asserted pretzel. To see the
orders explicitly, put the twist boxes in a row, joining
neighboring top ends and neighboring bottom ends, and close
the two outer top ends together and the two outer bottom
ends together. Put the even box last. Start up its right
strand, pass through the odd boxes from first to last,
alternating downward and upward, then go down the left
strand of the even box. Since the number of odd boxes
is even, the second pass traverses the odd boxes from last
to first in the same individual directions. This gives
the displayed word up to a cyclic shift and naming.
Both strands in each odd box are parallel and those in
the even one are antiparallel. Use the common twist hand
giving the prescribed signs.

For clarity, the signed word determines the diagram here
up to a change of viewing side. The graph is connected,
so \(B^2=B\) determines the diagonal bits up to simultaneous
complement by the equations on adjacent pairs. Fix the color
on the left of the initial oriented arc. This color alternates
at each visit. Knowing that color and whether the black
smoothing is oriented determines the cyclic order of the four
half-edges. Indeed exchanging the two possible local plane
orders exchanges the two color choices for the smoothing
joining incoming ends. The writhe sign then fixes the overpass.
Simultaneously complementing the diagonal bits with the
initial color fixed reverses all local orders and switches
all overpasses. This is a rotation in space changing the
viewing side. The cyclic orders specify the plane map by
thickening its edges and capping the face boundaries.

Conversely, in these pretzels the two adjacent negative
crossings alternate over and under along the bigon. Thus
the edges to \(x,y\) at each positive vertex have opposite
directions, giving \(H=0\). Within an odd box of size
three the first visits alternate over and under, so two
edges of its triangle belong to \(R\) and one to \(U\).
Consequently \(T+U-|R|=0\). Formula (3) gives exactly (1).

The strict negativity in (1) excludes diagrams of the
same knot with zero or one negative crossing by Fiedler's
formula and [Stoimenow's Theorem 2.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2FB9056DD0A0F15F0A69F6EFBDF8BBBA/S0010437X03000174a.pdf/gauss-diagram-sums-on-almost-positive-knots.pdf#page=5).
These are also minimal crossing diagrams. They alternate,
and every crossing interlaces another, so none is nugatory.
For a direct span check, in either checkerboard state the
two arcs at any one crossing lie on distinct face boundaries,
since a repeated face there would separate the two passages
by a curve through only that crossing. Hence changing the
first smoothing loses a circle. In the bracket the two
uniform states are the checkerboard states by alternation,
and each subsequent smoothing change gains at most one
circle. This makes both extreme terms unique. With \(c=p+2\)
crossings their exponent difference in the bracket variable
is \(2c+2(c+2-2)=4c\). On any connected diagram with \(c'\)
crossings the two uniform states together have at most
\(c'+2\) circles by the kernel argument above, so the span
is at most \(4c'\). Writhe normalization preserves the span.

For completeness a knot requiring two negative crossings
has no such diagram below four crossings. At four crossings
any isolated chords could be removed. On at most three
remaining crossings the only nonempty interlacement graph
without isolates is a triangle, by even degrees. Its word
is the two-strand three-crossing closure, where mixed signs
cancel, and three negatives are unavailable. With four
nonisolated vertices the graph is a four-cycle. Adjacent
negatives would give [opposite signs on equal rows](jones-seifert-flow.md#simplifying-the-actual-knot)
and hence the unknot by erasure. Opposite negatives give
the word and signs of \((1,1,2)\) as above. This handles
the small case of the conjecture.

## Checks and scope

The [comparison with the quadratic invariant](jones-sparse-negative.md)
applies the same directed counts to positive diagrams and to
arbitrarily many negatives each meeting just two positives and
no negatives.

The [checker](../scripts/jones-two-negative-minimum.py) takes
a braid or a Gauss word with writhe signs on both visits.
It reconstructs the checkerboard bits by the edge equations
for \(B\). For fixed initial color, the first visit is over
or under according to the product of its writhe sign,
\((-1)^{\text{position}}\) and \((-1)^{\Delta_i}\), up to a
common sign. Complementing a component does not affect the
directions of its interlacement edges. The input is assumed
classical. The program also computes the quadratic Conway
coefficient \(v_2\) by the [symmetrized Polyak–Viro formula](https://www.numdam.org/item/ASNSP_2003_5_2_2_237_0.pdf#page=23).
It is half the signed count of interlaced pairs whose first
visits are one over and one under.

~~~sh
python3 -S scripts/jones-two-negative-minimum.py --self-test
python3 -S scripts/jones-two-negative-minimum.py --gauss -5 1 2 3 4 -5 -6 4 1 2 3 -6
~~~

Tests compare with the Jones polynomial from braid closures
and from the binary state sum, including both six-crossing
minimizers. A small additional check uses the \(6!\) possible
matchings of even to odd positions in a six-crossing word.
For every matching passing the preliminary checks, it takes
all choices of two negative crossings. This gives 8,880
marked inputs, with 18 attaining equality including repeated
representations. The paper proof uses no enumeration.

[Lean](../Proofs/JonesTwoNegativeMinimum.lean) checks the
degree inequalities in (2) and (4), the strict comparisons
from eight crossings on, and the sum estimate and equality
conditions in (6). The graph counts, four-positive-vertex
case and identification of the diagrams are paper arguments.
