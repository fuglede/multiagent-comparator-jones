# Chord heights and Jones detection for a triangle basis

**Theorem (paper).** Suppose every negative crossing of a classical
knot diagram interlaces exactly two crossings, both positive. Let
\(G\) have the distinct neighborhood pairs as vertices, with two pairs
adjacent when their members interlace. If the triangles of \(G\)
form a basis of its binary cycle space, the Jones polynomial detects
the unknot.

The test is on the original diagram. There is no bound on the number
of crossings, components, wheels, or triangles sharing an edge.
In particular we can remove **both** short cycle tests of the
[wheel block theorem](jones-wheel-blocks.md) at cycle rank \(\rho\)
equal to the triangle count \(t\).
The [cycle edge argument](jones-cycle-edge.md) extends this
to a triangle basis after deleting all edges outside triangles.

For connected interlacement with a wheel, vanishing of the first five
coefficients of \(V(e^h)-1\) still requires **at least 37 triangles**.
With no wheel the [forest neighborhood theorem](jones-forest-neighborhoods.md)
applies. In all cases with \(1\le t\le14\) and connected interlacement
some coefficient through degree five is nonzero.

The argument has two parts. An integer height function controls the
induced cycles of a circle graph. Then plane parity forces any surviving
pentagons to use the same pair of nonadjacent vertices in a precise
way. Their number can be bounded using just the common neighbors of
that pair.

## An integer height on a circle graph

Here we only need a circle graph without a \(K_4\) whose triangles
span its binary cycle space. In our application independence excludes
a \(K_4\), and keeping one chord per pair represents \(G\) by the
[even common neighbor property](jones-sparse-negative.md#several-negative-classes).

Orient the circle. An interlacing triple has cyclic word
\(xyzxyz\) for a suitable ordering, and we direct its edges
\(x\to y\to z\to x\). These directions agree on shared edges.
Indeed the neighbors of \(x\) each occur once on each arc from
\(x\) to \(x\), with two adjacent exactly when they occur in the
same order on the two arcs. If two common neighbors of \(x,y\)
gave different directions on \(xy\), they would straddle \(y\)
in the same order on both arcs. This would give a \(K_4\).
Direct any remaining edges arbitrarily.

Choose a starting gap. On a directed edge assign the increment
\(1\) if its tail occurs first, and \(-2\) otherwise. Negate the
increment on reverse traversal. The increment around a triangle
is zero since the first visits are in cyclic order. The triangles
also span the rational cycle space. Indeed a full rank minor of
their incidence vectors modulo two lifts to an odd minor of their
oriented boundaries, and the cycle space has the same dimension.
Thus the increments sum to zero on every closed walk. Integrating
from one vertex per component gives an integer height. Modulo three
the height gives a proper coloring, increasing by one along every
directed edge.

### The two descents

Restrict to an induced cycle of length \(k\ge4\). For each chord,
all its nonneighbors on the cycle have both ends on the same side
of that chord, since they induce a connected path or a singleton.
Its other arc therefore contains just one visit to each neighbor.
Call this the short arc, referring only to the restricted word.
The short arcs of nonneighbors are disjoint. Neither can contain
an endpoint of the other. The two neighbors of a chord are
nonadjacent, so their short arcs are disjoint and meet its short
arc at opposite ends. Following these overlaps around the circle
gives the following cyclic word, with indices modulo \(k\) and
gaps named just before the displayed letters.
\[
          p_0\ 1\ q_0\ 0\ p_1\ 2\ q_1\ 1\ \cdots\
                  p_{k-1}\ 0\ q_{k-1}\ (k-1).
\]
Here \(p_i\) lies in short arc \(i\) alone, \(q_i\) in short arcs
\(i,i+1\). Equivalently a new chord sees the symmetric difference
of the two corresponding sets of indices.

Start in \(p_0\). The first visits are in order \(1,0,2,3,\ldots,k-1\).
Traversing the cycle in index order there are exactly two descents,
at \(01\) and \((k-1)0\). On one step the increment is
\[
       1+{\bf1}_{\text{edge directed backwards}}
          -3{\bf1}_{\text{descent}} .
\]
Thus if \(b\) edges are directed backwards, \(k+b=6\). In particular
**there are no induced cycles longer than six**. A square has two
forward edges and a pentagon has four.

Every rim edge is in a triangle, since the triangles span. A third
chord gives the forward direction on \(i,i+1\) exactly when it runs
from \(q_i\) to a gap outside both short arcs. Indeed the alternative
is to run between the two exclusive parts of the arcs, giving the
opposite cyclic order on the triple.

## Paying for the squares

Use \(s_j,Y,R_a=a s_4+Y\) from the
[five-vertex table](jones-wheel-blocks.md#a-more-general-test-with-counts).
Write \(W\) for the number of induced four-spoke wheels. In any block
and also in the whole graph we have
\[
          R_a\ \le\ 30s_5-(96-a)s_4-96W .                        \tag{1}
\]
In fact each wheel has a unique induced square and contributes
\(-192\). Use 96 of this for its square. For a square without a
hub choose a triangle on each of its two forward edges. Each chosen
chord sees both ends of that edge and at least one other rim vertex,
by the gap description. Since there is no hub it sees exactly three.
The gaps must be a doubleton and a singleton. This gives the forward
direction on just one of the two rim edges among these three vertices,
so the two chosen chords are distinct.

Each resulting five-set induces a \(K_{2,3}\) with two vertices
of the three-element part joined. It has exactly two induced squares
and contributes \(-96\), enough to assign 48 to each. Every five-set
used here is in the block of its rim. This proves (1), since only
induced pentagons have positive weight. In the absence of pentagons
we also have \(R_{90}\le-102W\). For this last bound simply charge
90 for each square with a hub to one of its wheels and use the same
two contributions for squares without a hub.

## The eight chords around a pentagon

Write the rim \(a,b,c,d,e\) in order, starting just after its one
backwards edge, and use indices \(0,1,2,3,4\) for the gaps. The
height colors on it, up to translation, are \(0,1,2,0,1\).
A third vertex on \(bc\) has color zero and joins \(q_1\) to a
disjoint gap containing no vertex of color zero. The only possibility
is \(p_4\). Similarly a third vertex on \(cd\) joins \(q_2\) to
\(p_0\). Call these chords \(A,B\), respectively. They interlace.

A third chord on \(ab\) joins \(q_0\) to one of \(p_3,p_4,q_3\),
and one on \(de\) joins \(q_3\) to one of \(p_0,p_1,q_0\). Both
have color two. The choices \(q_0p_4\) and \(q_3p_0\) interlace,
so cannot occur together. Reflecting the circle and reversing the
rim labels if necessary, we may therefore choose a chord \(T\)
on \(ab\) joining \(q_0\) to \(p_3\) or \(q_3\). In particular
\(A,B,T\) form a triangle. The two possible restrictions are
\[
\begin{array}{c|*{16}{c}}
{\rm I}  &B&b&T&a&c&A&b&d&B&c&T&e&d&A&a&e\\
{\rm II} &B&b&T&a&c&A&b&d&B&c&e&T&d&A&a&e .
\end{array}                                                     \tag{2}
\]

### Plane parity on the original diagram

Work in one connected interlacement summand and suppose
\(c_2=c_3=0\) in \(V(e^h)=1+\sum_{j\ge2}c_jh^j\).
Write \(J\) for the graph on the positive crossings outside the
pairs. The support of such a crossing consists of the pairs it
interlaces. Use the [rank identity](jones-pair-twins.md#strategy-and-notation)
before any promotions. Since \(\rho=t\), the
[links on components](jones-overlapping-pairs.md#there-is-only-one-overlap)
have cycle rank at most one. A nonedge within a component of \(G\)
occurs in supports an even number of times, giving one loop per
two occurrences. Thus at most one such nonedge occurs, and if
present it occurs twice. Call it the missing pair. In its presence,
every crossing seeing two vertices of the same component of \(G\)
is isolated in \(J\). Otherwise the tree on indices for its
component of \(J\) could include that link too, giving a second loop.

The [plane word test](jones-sparse-negative.md#sharpness-and-verification)
gives bits \(\sigma_i=\delta_{u_i}+\chi_i\) for a representative
\(u_i\) of each pair, with internal edge bit \(\chi_i\). For any
edge \(ij\) of \(G\),
\[
             \sigma_i+\sigma_j=1+a_{ij}\pmod 2,                  \tag{3}
\]
where \(a_{ij}\) counts **all** outside positive crossings seeing
both. Indeed the pair mates contribute \(\chi_i+\chi_j\) common
neighbors modulo two and all other pairs contribute evenly. An
isolated vertex of \(J\) has constant \(\sigma\) on its support,
by [the same parity calculation](jones-pair-components.md#why-the-enlarged-color-sum-is-valid).
These bits are independent of the height coloring.

### Which supports are possible?

Restrict a support to (2). It is the set of letters occurring
once in a contiguous interval of the cyclic word. It can contain
at most one nonedge. The following table lists the possibilities
of size at least two that are cliques, and all others that use
at least two letters of \(A,B,T\). Juxtaposition denotes a set.

| Type | Supports |
|---|---|
| Cliques in both | \(ae,bT,abT,aT,cA,bcA,bA,dB,cdB,cB\) |
| Further cliques in I | \(de\) |
| Further cliques in II | \(eT,deT,dT\) |
| Meeting the central triangle at least twice, both | \(bBT,abBT\) |
| Further such sets in I | \(cBT,cdBT\) |
| Further such sets in II | \(dAT,deAT\) |

For a direct way to check the table, take the sixteen gaps numbered
from zero just before the initial \(B\). For each pair \(i<j\)
toggle membership from position \(i\) through \(j-1\), discarding
sets with two or more nonedges. The intervals for \(dB\) and
\(deT\) in II are uniquely \([7,9)\) and \([10,13)\), respectively.
The [checker](../scripts/jones-chord-heights.py) also checks the
other sets containing each candidate missing pair.

By (3) the sum of the three support counts on the central triangle
is odd. Thus a missing pair exists and is \(bB,cT\) in I or
\(bB,dA\) in II. In II the reflection interchanging \(a,e\), \(b,d\)
and \(A,B\) preserves the cyclic word up to reversal and rotation,
so take \(bB\). For each candidate the only further nonclique
support containing that missing pair is the pair itself. Thus
all supports of size at least two under consideration are constant
in \(\sigma\), by isolation.

In every remaining case \(AB,AT,Ae\) occur in no support. Hence
\(B,T,e\) have the same bit and \(A\) the other bit. We use that
any edge with equal bits needs a support.

* With \(cT\) missing in I, \(c\) agrees with \(T\). The edge \(aB\)
  has no support, and \(bc\) can be covered only via \(bcA\).
  Thus \(a,b\) both disagree with \(T\). This is impossible since
  every support covering \(ab\) contains \(T\).
* With \(bB\) missing, \(b\) agrees with \(B\). Again \(bc\) can
  be covered only via \(bcA\), so \(c\) disagrees with \(B\).
  Since \(cd\) can be covered only via \(cdB\), \(d\) agrees with
  \(B\). This excludes I because \(dT\) has no support there.

In II we now have \(d,B,e,T\) all of the same bit, with \(c\)
on the other side. Thus the edges \(dB,de\) require the two
specific supports **\(dB\) and \(deT\)** on these eight letters.

## At most two pentagons per square of the missing pair

Assign each pentagon one realization of II and send it to the
induced square on \(a,b,c,B\). Its opposite pair \(b,B\) is the
fixed missing pair of the summand. We show that ordering the other
two vertices as \(a,c\) determines the pentagon.

First the direction around the circle in (2) is fixed. With this
direction both edges from \(a\) to \(b,B\) point away from \(a\),
by the triangles with \(T\). Reversing the circle would reverse
both directions. The restriction
\[
                            B\,b\,a\,c\,b\,B\,c\,a
\]
then determines which vertex is \(b\) and which is \(B\), since
only one occurrence of \(a\) is followed by \(c\).

Suppose two different choices \(d,d'\) occur. They have the same
height color since each completes the triangle on \(cB\). Thus
they are nonadjacent. Each occurs once between the second \(b\)
and second \(B\), and again between the second \(c\) and second
\(a\). Choose \(d\) first in the former interval. The outside
chord giving \(dB\) for this choice surrounds the segment from
\(d\) through \(B\), excluding the bounding \(b,c\), by the
unique gaps above. It must see \(d'\) as well. This gives another
missing pair \(dd'\), a contradiction.

With \(d\) fixed, any two choices \(e,e'\) again have the same
height color. Indeed all choices of \(T\) complete \(ab\) and
each \(e\) completes \(aT\). The first visits of \(e,e'\) are
between the second \(c\) and second \(d\), the other visits after
the second \(a\) and before the initial \(B\). For the earlier of
the two first visits the forced interval for \(deT\) also contains
the later visit and excludes its mate. This is again impossible.
It proves uniqueness of the rim, regardless of possible choices
of its extra chords.

Writing \(m\) for the number of common neighbors of the missing
pair, we have proved
\[
                         s_5\le 2s_4,\qquad
                         s_5\le 2\binom m2 .                     \tag{4}
\]
All these pentagons belong to one block, since each lies in a
2-connected subgraph containing both ends of the missing pair.
Also \(m\ge4\), from \(a,c,A,T\).

## The coefficient estimate

Use the [summand and unit argument](jones-sparse-negative.md#the-remaining-graphs)
and the [wheel block reduction](jones-wheel-blocks.md#reduction-and-the-upper-rank).
The triangle basis property holds separately on each summand.
The forest case is already known, so consider connected interlacement
with a wheel, and continue to assume \(c_2=c_3=0\).

If \(s_5=0\), (1) gives \(R_{96}\le0\) in each block. This suffices
for the whole wheel block argument, including the case of an added
link. Moreover \(R_{90}\le-102W\) proves the same
[37-triangle bound](jones-wheel-blocks.md#how-many-triangles-are-needed-with-a-wheel).

Suppose \(s_5>0\). There is one loop of links from the missing pair
\(bB\). Every other link is a tree link after deleting the loop.
The two occurrences of the missing pair are isolated vertices in
\(J\), so they survive all twin promotions. In the
[one missing pair reduction](jones-wheel-blocks.md#a-link-in-a-graph-with-a-triangle-basis)
the final graph has rank \(t+1\), with a new path \(b,p,B\). Removing
\(p\) leaves the original blocks and tree attachments. In particular
the common neighbors are unchanged. Let \(P\) count induced paths
of length three between \(b,B\) in this remainder.

By (1) and (4), before adding \(p\),
\[
             R_{60}\le30s_5-36s_4\le12s_5\le24\binom m2 .
\]
Equations (3) and (5) of the wheel block proof bound
\(\mathcal D=c_5-6c_4\), including the missing-label correction,
by
\[
   \mathcal D\le 24\binom m2+60m-36\binom m2+30P-48-6t-30q ,
\]
where \(q\) counts diamonds. Those two estimates precede the
use of any bound on the old blocks.

Let \(s\) be the number of triangles in the block of \(b,B\).
We have \(q\ge s-1\) and \(s\ge m+P+1\). For the latter bound
take the spokes from \(b,B\) in the block and the \(P\) edges
between their exclusive neighbor sets. Every path here lies in
the block, and these edges and spokes have rank \(m+P-1\).
Connecting the neighborhood of \(b\) adds at least \(m-1\ge3\)
further edges, since none of the chosen edges is internal to it.
Thus
\[
              \mathcal D\le -6(m-2)(m-3)-18-6P<0 .
\]
This settles every case with a pentagon by degree five and
completes the proof.

## Example and checks

The exceptional pentagon really can occur with \(c_2=c_3=0\).
Use II on \(a,b,c,d,e,A,B,T=0,1,\ldots,7\). The following word
inserts the five labels \(bBT,bB,cA,dB,deT\) numbered 10 through 14.

~~~text
10 11 6 1 11 7 10 0 12 2 5 12 1 13 3 6 13 2 14 4 7 3 14 5 0 4
~~~

Add leaves by replacing the first \(v\) with
\(z\,(z+1)\,(z+2)\,i\,v\,(z+2)\,(z+1)\,z\,i\)
for \((v,i,z)=(0,8,15),(2,9,18)\).
Use the [pair replacement](jones-sparse-cycles.md#examples-in-every-order-from-four-on)
on 0 through 9 with internal bits zero and negative multiplicities
\((9,6,10,6,5,7,9,10,1,1)\). The other letters are positive.
The checkerboard bits on pairs can be taken to be one at \(a,c,A,8,9\)
and zero elsewhere, with each negative or label opposite the bit of
the pairs it sees. This gives a classical 95-crossing example with
11 basis triangles, ten induced squares, one induced pentagon and
\[
                        V(e^h)=1+450h^4-900h^5+O(h^6).
\]

The [checker](../scripts/jones-chord-heights.py) verifies the rim
directions, the two support tables, plane parity and the example
using the [diagram command](../scripts/jones-sparse-cycles.py).
[Lean](../Proofs/JonesChordHeights.lean) checks the height arithmetic,
the bit deductions and the final inequality. The graph arguments
and the application to knots are paper proofs.

~~~sh
python3 -S scripts/jones-chord-heights.py
lean Proofs/JonesChordHeights.lean
~~~
