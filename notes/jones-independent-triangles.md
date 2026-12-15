# Jones detection with independent triangles

**Theorem (paper).** Suppose every negative crossing of a
classical knot diagram interlaces exactly two crossings, both
positive. Form \(G\) on the distinct pairs that occur as these
neighborhoods, joining pairs when their members interlace.
If the triangle boundaries of \(G\) are linearly independent
over \(\mathbb F_2\), the Jones polynomial detects the unknot
on this class.

Equivalently, every nonempty selection of triangles must have
an edge used an odd number of times. There is no bound on
the number of triangles through an edge, the cycle rank, or
the number of positive crossings outside the pairs.
The [two-obstruction theorem](jones-triangle-obstructions.md)
gives an equivalent test, absence of a four-clique and of an
induced octahedron.

## Reduction to one or two vertices

The [forest neighborhood theorem](jones-forest-neighborhoods.md)
already handles summands with no wheel, including summands
without triangles. Work on a connected interlacement summand
with a wheel and \(c_2=c_3=0\), where \(c_i=[h^i]V(e^h)\). We use the
[clique separator reduction](jones-clique-separators.md).
The [triangle basis case](jones-chord-heights.md) already
includes the determinant argument. In the remaining case
the cycle rank is one more than the triangle count.
There is just one atom \(Q\) with this excess. We can assume
it contains a four-spoke wheel and every edge is in a triangle.
It has no clique separator. By the
[period](jones-chord-period.md), [period ten](jones-nested-pentagons.md)
and [period nine](jones-period-nine.md) results it suffices to
consider \(K=7,8\).

We recall the data on \(Q\).

* Project the chords from the point \(P\) in the sole bounded
  region outside all geometric triangles. Their angular intervals
  have length less than half a turn. In positive order, alternating
  endpoints give an edge from the earlier start to the later one.
  Each step increases the level by one or two modulo \(K\).
  A circuit is a directed cycle of total length \(K\).
  Every enclosing induced cycle is a circuit, and every induced
  pentagon encloses \(P\).
* A vertex on some circuit is active. Each circuit expands to a
  unit circuit by replacing length-two steps with pairs of unit
  steps. By the [common level theorem](jones-common-levels.md)
  we can assume some level is compulsory, meaning every circuit
  visits it. Each such level has just one active vertex. These
  vertices are precisely the vertices with disconnected neighborhoods.
* Each edge between equal checkerboard bits must be covered by
  a consecutive string of two or three distinct letters forming
  a clique, by the [interval condition](jones-clique-separators.md#a-necessary-interval-condition-on-the-exceptional-atom).
  On deleting letters the restriction of any such string is
  still consecutive and forms a clique.

**Representatives.** Take \(H_i\) as in the
[containment argument](jones-common-levels.md#comparing-different-circuits),
containing all active intervals at level \(i\). We may choose
each \(H_i\) active. Indeed in the only case needing proof
the construction gives \(m\to H_i\to n\) with \(m,n\) active at
\(i-1,i+1\). Take a compulsory level distinct from \(i\),
which exists since the construction uses two different active
vertices at \(i\). Start at its unique active vertex, follow a
unit circuit as far as \(m\), take the two new steps, and return
from \(n\) along another unit circuit. This has length \(K\).

Consecutive representatives overlap and neither contains the
other. For instance \(H_i\) has a unit successor inside
\(H_{i+1}\) and crosses that successor. The analogous predecessor
argument excludes containment in the other direction. So the
representatives give a unit circuit. There is an edge
\(H_{i-1}\to H_{i+1}\) exactly when \(i\) is not compulsory.
Indeed enlarge the ends of any step skipping \(i\), using
the containment lemma at distance two. The converse follows by
taking the shortcut on the representative circuit. Thus their
word comes from the successive pairs
\[
                        i,\ i-2\qquad (i\bmod K)
\]
by reversing the order in a pair exactly when \(i-1\) is compulsory.
Here \(i\) denotes a start and \(i-2\) an end. This follows by
comparing the end at \(i-2\) with the three successive starts at
\(i-1,i,i+1\).

**Splitting.** Split a compulsory vertex into two terminals
according to its neighborhood components. By the common level
theorem the resulting graph \(H\) is connected with a triangle
basis. The terminals are not cut vertices, since removing the
original vertex leaves a connected graph. At each other vertex
its neighborhood graph is unchanged up to renaming. In a graph
with a triangle basis a disconnected neighborhood forces a cut
vertex, by the same rank argument used for splitting. The converse
holds simply by connectivity. So the cut vertices of \(H\) are
precisely the other compulsory vertices.

The blocks of \(H\) form a chain between the terminals. A branch
off that chain would still have a cut vertex after identification.
There are no bridges since all edges are in triangles. Each
block has two distinguished endpoints, consecutive compulsory
vertices along a unit circuit, with the two copies of the original
vertex used at the ends of the chain. Indeed the circuit lifts
to a path between the copies, since the incoming and outgoing
neighbors are the two components at a compulsory vertex.

No block has adjacent endpoints. For distinct original vertices
their edge would give a clique separator, with a third vertex
of its triangle inside the block and the complementary circuit
path outside. In the single block the copies are nonadjacent by
construction. Hence successive compulsory levels have gaps at
least three, by the representative circuit and its shortcuts.
There are at most two. If there are two, the gaps are \(3,4\),
\(3,5\) or \(4,4\).

In the two-block case, choosing an induced path between the
endpoints in each block gives an enclosing induced cycle in
\(Q\). There are no cross edges, and this cycle cannot be
a sum of triangles since it fails to lift to a cycle after
splitting. Thus each induced path runs in level order through
its own gap. To see the orientation, use the representative path
in the other block. Conversely every enclosing induced cycle
is obtained this way.

## The estimate to prove

Write \(t,q\) for the triangle and diamond counts of \(Q\).
Let \(A,B\) count enclosing induced squares and pentagons.
For \(C(n)=\binom n3\), put
\[
                D=\sum_{xy\ \mathrm{nonedge}}C(|N(x)\cap N(y)|)
\]
over unordered pairs of distinct vertices in \(Q\). Use the
[five-vertex estimate](jones-cycle-edge.md#which-cycles-need-to-be-counted)
to pay for all squares of zero winding. Each wheel has just
one induced square. After using 60 for that square and 36 for
each of its two occurrences in \(D\), it has \(192-60-72=60\)
left. As there is at least one wheel,
\[
                     R_{60}(Q)\le60A+30B-36D-60 .
\]
Thus it suffices to prove
\[
                F=108+6t+30q+36D-60A-30B>0 .                    \tag{1}
\]
This gives \(c_5-6c_4<0\) on the original summand by the
[upper rank reduction](jones-clique-separators.md#where-the-short-cycles-contribute).

Each triangle lies in one block after splitting. With \(s\)
triangles, \(n\) vertices and \(q'\) diamonds in such a block,
write \(w=s-n+2\). We use the
[diamond count](jones-wheel-blocks.md#a-link-in-a-graph-with-a-triangle-basis)
and [subgraph bound](jones-cycle-edge.md#a-subgraph-bound-for-diamonds).
If a connected subgraph on \(h\) vertices has rank \(r\)
and at least one edge then
\[
             s\ge r,\qquad w\ge\max(0,r-h+2),\qquad
             q'=s-1+w+\sum_e\binom{m_e-1}{2},                    \tag{2}
\]
where \(m_e\) counts triangles at edge \(e\). The equality follows
by expanding \(\binom{m_e}2=(m_e-1)+\binom{m_e-1}2\).
Diamonds survive splitting because their two triangles share
an edge.

## One compulsory level

Call it zero and write \(i\) for \(H_i\) when naming individual
vertices. The representative word is
\[
          0,\ K-2,\ K-1,\ 1,\ 2,\ 0,\ 3,\ 1,\ 4,\ 2,\ \ldots,\
                     K-1,\ K-3 .
\]
The two occurrences of 0 are the ends of the same chord. In
the split graph the representative path from 0 to its other
copy at \(K\) has all its distance-two edges. Its rank is \(K-1\).

The unit edges between levels 2 through \(K-2\) join opposite
bits. Indeed in this word no consecutive clique string can
cover such an edge. Thus each distance-two edge within that
range has equal bits. Its support string must use the start
at \(i+2\) and the end at \(i\) for the edge \(i\to i+2\).
Consequently **every circuit step between these two levels uses
both representatives**. Enlarge the head to its representative.
The tail still crosses it by the containment lemma. A proper
alternative tail would have an end intervening in the support
string, yet it misses the representative tail. The same holds
for an alternative head.

### Period eight

There is only one possible enclosing square, \(0,2,4,6\).
Let \(a,b\) count common neighbors of \(0,3\) and of \(0,5\),
respectively. Let \(L\) count induced three-edge paths from
0 to 4 through levels \(1,3\) or \(2,3\), and their reflections
from 4 to 0 through \(5,6\) or \(5,7\). Here and below a list of
levels allows any vertices at those levels. We have
\[
               B\le ab+L,\qquad D\ge C(a)+C(b),\qquad t\ge5+L .
\]

For the first bound, the pentagons using the step \(3\to5\)
have at most \(ab\) choices. The others have level lists
\[
          01346,\quad02346,\quad02456,\quad02457 .
\]
Indeed list the compositions of eight into five ones and twos
starting at zero. The lists \(01246,02467\) would have a chord
from 0 since the representatives at 2 and 6 are forced.
Each of the four remaining lists uses one counted path with
the rest fixed by \(4\to6\) or \(2\to4\).
The second bound uses the two specified nonedges.
For the third, start with the representative subgraph of rank
seven. Add each new internal vertex of the paths with one edge
to its corresponding endpoint. These roles are disjoint by
level. The middle edges are distinct, and only \(1\to3,5\to7\)
can already be present, since the paths are induced. This gives
rank at least \(7+L-2\).

Now \(30ab-36C(a)-36C(b)\le198\) by \(2ab\le a^2+b^2\)
and \(15x^2-36C(x)\le99\) for nonnegative integers. The latter
has its maximum at three by consecutive differences. Hence
(1) and (2) give \(F\ge198+6L-198>0\), since the two representative
paths just displayed contribute to \(L\).

### Period seven

The representative word is
\[
                        0\ 5\ 6\ 1\ 2\ 0\ 3\ 1\ 4\ 2\ 5\ 3\ 6\ 4 .
\]
Use \(s_i,e_i\) for the starts and ends of these intervals.
Reflect if necessary so that 0 has bit opposite to 3, since
3 and 4 have opposite bits. Then 0 has the same bit as 2.

There are exactly two **active choices on two-step paths**
from 0 to 3 advancing three levels, namely 1 and 2. Indeed
the intervening chord has level 1 or 2, its start in \(I_0\)
and its end in \(I_3\). A proper alternative lies inside
\(I_1\) or \(I_2\). Its start cannot fall between \(s_2,e_0\),
as a support string must cover \(0,2\) there. Such a chord
starting there would lie inside \(I_2\) in either case. Hence
it must be inside \(I_1\), starting between \(s_1,s_2\) and
ending between \(s_3,e_1\). This prevents support strings
covering either \(0,1\) or \(1,3\), since the respective
strings would have to contain the alternative as well as 1.
That forces the bits of 0 and 3 equal, a contradiction.

Let \(T\) be the analogous set of active choices from 4 to 0
advancing three levels, and \(b=|T|\ge2\). There is no need
for a constant bound on \(b\). We have \(A\le 2+b\), since a
square has one unit step. Its level list is \(0135,0235,0245\)
or \(0246\), with \(3\to5\) or \(2\to4\) fixed.

Let \(L\) count induced paths on levels \(0123\) from 0 to 3
and \(4560\) from 4 to 0. The pentagon lists \(01235,02456\)
give at most \(L\) pentagons. Again \(01245,01246,01356,02356\)
are excluded by a chord from 0 to a forced representative.
All other pentagons have form
\[
                         0,\ a,\ z,\ u,\ c                       \tag{3}
\]
with \(a\) at level 1 or 2, \(z\) at 3, \(u\) at 4 and \(c\)
at 5 or 6. Enlarging \(z\) to 3 still gives an edge from \(a\).
Indeed \(a\) meets \(I_0\) disjoint from \(I_3\), and cannot
contain \(I_3\) since it lies in \(I_1\) or \(I_2\). Likewise
\(u\) can be enlarged to 4 for the edge to \(c\).
Thus \(a\in\{1,2\}\) and \(c\in T\).

Every such \(z\) crosses **both** 2 and 4. In fact
\(s_z<e_2\) by the edge from \(a\), and \(e_z>s_4\) by the
edge to \(u\). Neither endpoint can intervene between
\(s_4,e_2\). If its start intervened, \(z\) would be inside
4, and if its end intervened, inside 2. Either contradicts the
support string on \(2,4\). Hence
\(s_3\le s_z<s_4<e_2<e_z\le e_3\), proving the claim.
By reflection every such \(u\) crosses 3 and 5.

Write \(Z\) for 3 together with the choices of \(z\), and
\(r=|Z|-1\). For each choice \(u\ne4\) put
\[
                  d_u=|N(u)\cap Z|,\qquad b_u=|N(u)\cap T|.
\]
Both are positive. Counting (3) by \(u\) gives
\[
        B\le L+(r+1)b-1+\sum_{u\ne4}(2d_ub_u-2).                  \tag{4}
\]
Indeed for \(u=4\), \(a=2\) would give a chord. For \(z=3\),
\(c=5\) would give a chord. In the first term for \(u=4\)
this excludes one choice, and for each other \(u\) it excludes
two since \(3\in N(u)\cap Z\) and \(5\in N(u)\cap T\).

The matching lower bounds are
\[
\begin{aligned}
 t&\ge6+(b-2)+r+L+\sum_{u\ne4}(d_u+b_u-1),\\
 q&\ge t-1+\binom r2,\\
 D&\ge1+C(b+1)+\sum_{u\ne4}C(d_u+b_u).
\end{aligned}
\]
For rank, start with the representatives. Each additional
member of \(T\) attaches to 4 and 0, each additional \(z\)
to 2 and 4. Then add each \(u\) with the indicated edges.
On the paths counted by \(L\) the two internal vertices miss
the opposite endpoints. Thus both lie outside these sets and
the representatives. Add each with its terminal edge and
count the distinct middle edges as before. This proves the
first inequality. For the second, the edge \(2,4\) has at
least \(r+1\) triangles in (2). For the third, \(0,3\) have
common neighbors \(1,2,5\), and \(0,4\) have \(T\) and 2.
Each nonedge \(4,u\) has all the counted neighbors of \(u\)
in \(Z,T\) as common neighbors.

Inserting these bounds in (1), the term for each \(u\ne4\)
is nonnegative. With \(j=d_u+b_u\ge2\) it is at least
\[
                36(j-1)+36C(j)-15j^2+60\ge0
\]
by checking \(j=2,3\) and taking differences thereafter.
Dropping \(6L\) as well leaves
\[
 F\ge168-54b+36C(b+1)+(36-30b)r+15r(r-1)\ge72 .
\]
For the last inequality the minimum in \(r\) is at \(r=b-1\)
by differences. Substitution gives \(72+3(b-2)(b-3)(2b+5)\).
This completes the one-block case.

## Two compulsory levels

The two blocks have the same endpoints \(x,y\) after identification.
For a block write \(c\) for the number of common neighbors
of its endpoints, and \(p\) for the number of induced three-edge
paths between them. Write \((a,p_a),(b,p_b)\) for these data
on the two sides, taking \(a\ge b\). Then
\[
                        A=ab,\qquad B=a p_b+b p_a .
\]
Indeed each path has at least two edges. In a gap of length
three there are at least two common neighbors by the representative
path. In a gap of length five there are none since steps have length
at most two. We give two restrictions using the word.

**A gap of length four has at most two common neighbors.**
Temporarily start the levels at the first endpoint 0, with
other endpoint 4. Every common neighbor lies at level 2,
inside \(I_2\), with start in \(I_0\) and end in \(I_4\).
It crosses 1 and 3, since
\(s_1<s_2<e_0<s_3<e_1<s_4<e_2<e_3\).
If there were three such chords including 2, restrict to
these and the other representatives. Their starts would form
a consecutive group between \(s_1,e_0\), their ends another
group between \(s_4,e_3\), in reverse order. Neither occurrence
of the middle chord can participate in a clique string of size
at least two. Also \(0,1\) cannot be covered since these three
starts separate \(s_1\) from \(e_0\), with no other neighboring
occurrences of 0 and 1 within a clique string. This leaves an
uncovered triangle on 0, 1 and the middle chord, impossible
with two checkerboard bits.

**A gap of length three with at least four common neighbors
has endpoints of equal bit.** In levels from 0 to 3, restrict
again to the representatives and the common neighbors on this
side. The neighbors all have starts in \(I_0\) and ends in
\(I_3\). Since they lie in \(I_1\) or \(I_2\) their starts form
a group from \(s_1\) to \(s_2\), their ends a group from
\(e_1\) to \(e_2\). The intervening letters are \(e_0,s_3\).
If the endpoint bits differed, each common neighbor would
need a support with one of them. Only the last two starts
could give a string with 0, and only the first two ends a
string with 3. This follows also from the reversed pairs at
the compulsory levels in the representative word.
Four would require disjoint pairs, each itself an edge to
fit in a clique string. The first pair in start order would
then be first in end order as well, so every cross pair would
be adjacent. This is a \(K_4\), contradicting independence.

### The cost within a block

Use the notation of (2) for a block with data \(c,p\).
Take the neighbors of each terminal exclusive to it, with
\(m\) vertices in total. The \(p\) paths are the edges between
the two exclusive sets. For each of the \(m\) vertices let
\(d\) denote its degree in these edges and put \(J=\sum C(d)\).
These triples contribute to \(D\) using the nonedge between
the vertex and the opposite terminal. The pairs are distinct
within and across blocks, and separate from \(xy\). Thus
\[
                          D\ge C(a+b)+J_a+J_b .
\]

Write \(\epsilon=1\) if \(c=0\) and zero otherwise. In the
block take both terminal stars, the \(p\) edges and trees
in each terminal neighborhood. The trees add at least
\(m-2\epsilon\) further edges. When there are common neighbors,
contract them to a point for the purpose of choosing the trees,
so every counted edge involves an exclusive neighbor.
This is a connected subgraph whenever \(c+p>0\). Its order
is \(2+c+m\), its rank at least \(c+m+p-1-2\epsilon\).
By (2), \(w\ge p-1-2\epsilon\). Also \(s\ge2\) and
\(s\ge2c-2\) by [the terminal star bound](jones-cycle-edge.md#terminals-in-different-blocks).
Put
\[
             M(c,p)=6s+30q'+36J .
\]
For \(c+p>0\) we obtain
\[
     M(c,p)\ge36c-96-132\epsilon+66p+36m+36J .                   \tag{5}
\]
Whenever \(p=0\) we can simply use \(M\ge36s-30\).

For clarity the expression to bound is
\[
  F\ge108+36C(a+b)-60ab+
            [M(a,p_a)-30b p_a]+[M(b,p_b)-30a p_b].              \tag{6}
\]

### At most three choices on either side

Here \(a\le3,\ b\le2\) by the possible gaps and the
length-four bound. For \(p>0\) we have \(m\ge2\). For any
integer \(k\) between zero and three, (5) gives
\[
 M(c,p)-30kp\ \ge\
 \begin{cases}
     36c-30 & c\ge2,\ k\le2,\\
     18 & c=1,\ k\le2,\\
     36c-72 & c\ge1,\ k=3,\\
     -228 & c=0 .
 \end{cases}                                                     \tag{7}
\]
For \(k\le2\) use \(66p-30kp\ge6\).
For \(k=3\) sum \(36+36C(d)-12d\ge12\) over the
exclusive neighbors, using \(\sum d=2p\).
These bounds hold for \(p=0\) too by \(s\ge\max(2,2c-2)\).
For \(b\ge1\), inserting (7) in (6) gives at least
84, 84, 96, 114, 186 for \((a,b)=(1,1),(2,1),(2,2),(3,1),(3,2)\)
respectively.
If \(b=0\), the gaps are three and five, so \(a\ge2\).
For \(a=2\) the length-five gap gives \(m\ge4\) and
\(p_b\ge3\) on its representative path with shortcuts.
Thus (5) gives at least \(-228+144+18=-66\) on the second
side, so \(F\ge108+42-66>0\).
For \(a=3\) use the first side's
\(M\ge36s-30\ge114\), since \(b=0\), giving
\(F\ge108+36+114-228>0\).

### Four or more choices on one side

Now \(a\ge4\). Its gap has length three, so the endpoint bits
are equal. The other gap has length four or five. Count its
induced three-edge paths in groups by the two internal levels,
measured from its initial endpoint. The possibilities in order
are
\[
 \begin{array}{c|ccc}
       4 &(1,2)&(1,3)&(2,3)\\
       5 &(1,3)&(2,3)&(2,4).
 \end{array}
\]
Write \(p_1,p_2,p_3\) for the group sizes, so their sum is \(p_b\).

**Within each nonempty group at least one internal vertex is
fixed.** To prove this, close each path by the same two-edge
path on the side of length three. In each internal position the
intervals are nested. They are at the same level and contain
the same endpoint of the corresponding terminal interval.
Enlarge either position to its largest possible interval.
This preserves the edge between positions since there is still
overlap and neither can contain the other. Indeed the first
interval meets the initial terminal interval and misses the
final one, with the reverse true for the second. Here disjointness
for nonconsecutive intervals follows from the enclosing induced
pentagon. The same disjointness from the fixed closing vertex
holds for each choice. Thus the two largest choices give a
pentagon together.

Since the endpoints have equal bits, some edge of this
three-edge path joins equal bits. Its support restricts to
the start and end bounding the overlap of the two incident
intervals, the unique consecutive pair covering the edge in
the pentagon word. A smaller choice at either internal position
on this edge still crosses the other endpoint when that endpoint
has its largest choice. This would insert a nonadjacent letter
in the clique string, as in the
[nested pentagon argument](jones-nested-pentagons.md#a-nesting-lemma).
This proves the assertion.

Hence \(J_b\ge\sum_i C(p_i)\) by taking triples of edges
at the fixed internal vertex of each group. These triples
are distinct even when two groups have the same fixed vertex.
Also \(m\ge p_1+p_3+2\epsilon\) on this side. The first and
third groups use disjoint vertices by level and by which
terminal they see. Each nonempty group uses one more vertex
than edges, and for a gap of length five both occur on the
representatives.

On the first side \(M(a,p_a)-30b p_a\ge36a-30\)
by the first bound of (7), whose proof needs only \(b\le2\).
Consequently (5) and (6) give, with
\(f_a(j)=36C(j)+(66-30a)j\) and \(g_a(j)=f_a(j)+36j\),
\[
 \begin{aligned}
 F\ge{}&36a-78+36C(a)+g_a(p_1)+f_a(p_2)+g_a(p_3)\\
       &+36(C(a+b)-C(a))-60ab+36b+60(1-\epsilon).
 \end{aligned}
\]
The second line is zero at \(b=0\). At \(b=1,2\) it is
\(36\binom a2-60a+96\) and \(36a^2-120a+132\)
respectively, both positive.

To minimize the first line take differences in \(j\), namely
\(36\binom j2+66-30a\) for \(f\) and 36 more for \(g\).
The minima over nonnegative integers give

| \(a\) | \(\min f_a\) | \(\min g_a\) | Lower bound |
|---:|---:|---:|---:|
| 4 | −126 | −36 | 12 |
| 5 | −216 | −108 | 30 |
| 6 | −312 | −198 | 150 |

For \(a\ge6\) the minimizers at \(a+1\) are at most \(a\)
by the same differences. Thus on increasing \(a\) by one
the minimum of the line increases by at least
\(36+36\binom a2-90a>0\). This finishes (1).

In all cases of excess one with a wheel the first five coefficients
cannot vanish together. Combining with the earlier zero-excess argument
and applying the [unit argument](jones-sparse-negative.md#the-remaining-graphs)
to all interlacement summands proves the theorem.

## Examples and verification

The [checker](../scripts/jones-independent-triangles.py) gives
classical diagrams for every case of the splitting argument.
Each example has a wheel, one atom, no erasures, \(c_2=c_3=0\),
and cycle rank \(t+1\) for \(t\) independent triangles. The rows use
the [pair replacement](jones-sparse-cycles.md#examples-in-every-order-from-four-on)
with internal bits zero. The base words and multiplicities are
in the script.

| Crossings | Period | Compulsory levels | \(A\) | \(B\) | \(c_4\) | \(c_5\) |
|---:|---:|---|---:|---:|---:|---:|
| 65 | 7 | 0 | 4 | 3 | 198 | 126 |
| 75 | 8 | 0 | 1 | 7 | 156 | 42 |
| 74 | 7 | 0 and 3 | 4 | 4 | 240 | 42 |
| 76 | 8 | 0 and 3 | 0 | 12 | 174 | 168 |
| 74 | 8 | 0 and 4 | 1 | 3 | 144 | −162 |

In the fourth example there are four common neighbors on the
side of length three. Each of the three patterns on the other
side occurs once. The twelve pentagons arise by taking all
combinations. The script recovers the period geometrically,
tests the vertex splits, counts the enclosing cycles and
compares (1) with the full graph score. The coefficients use
the degree-five formulas.

[Lean](../Proofs/JonesIndependentTriangles.lean) checks the
one-block numerical inequalities, the exclusive degree bound
and the minimum for all \(a\ge4\), including the induction.
The small cases of (7) are also checked in the script. The
diagram reductions and geometric arguments are paper proofs.
The [diagram checker](../scripts/jones-sparse-cycles.py) can now
test triangle independence directly without splitting the graph.

~~~sh
python3 -S scripts/jones-independent-triangles.py
lean Proofs/JonesIndependentTriangles.lean
~~~
