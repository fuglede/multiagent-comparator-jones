# Common levels of enclosing cycles

**Theorem (paper).** In the [clique separator theorem](jones-clique-separators.md)
one can add a fourth sufficient test for an atom.

4. Its triangles are independent in the binary cycle space and
   the neighbors of each vertex induce a connected graph.

In particular, suppose every negative crossing of a classical
knot diagram interlaces just two crossings, both positive, and
the graph on their distinct neighborhood pairs has independent
triangles. In a counterexample to Jones detection, all the
enclosing cycles of the exceptional atom must pass through a
common vertex. Its neighborhood has exactly two components.
Splitting the vertex accordingly gives a connected graph with
a triangle basis. The [one- and two-block proof](jones-independent-triangles.md)
uses this to finish detection with independent triangles.

We prove the structural statement first. Use the
[period theorem](jones-chord-period.md) on a connected circle
graph \(Q\) with no clique separator, every edge in a triangle,
\(t\) independent triangles and cycle rank \(t+1\). Fix the
uncovered point \(P\), angular intervals \(I_z\), levels \(h\)
and period \(K\). Throughout assume \(K\ge7\). The application
to Jones detection will only require seven and eight.

## Comparing different circuits

Use the word circuit here for a directed cycle of total length
\(K\). Every enclosing induced cycle is a circuit. Each circuit
can be expanded into a **unit circuit** by replacing each
length-two edge with the other two edges of an incident triangle.
Call a vertex active if it occurs on some circuit.

Fix a unit circuit \(X\) with vertices \(X_i\) at levels \(i\)
modulo \(K\). Lift their intervals to the real line with starts
and ends denoted \(s_i,e_i\), so
\[
           s_i<s_{i+1}<e_i<e_{i+1},\qquad
           s_{i+K}=s_i+2\pi,\quad e_{i+K}=e_i+2\pi .
\]
Indeed the crossing of consecutive chords is in the overlap.
Following the segments between crossings lifts the angular walk
in these same intervals. The shift after a lap is one turn by
the circulation formula, even if some segments run backwards.
No two intervals of this circuit contain one another, and
\(e_i<s_{i+3}\) since levels three apart cannot be adjacent.

**Containment lemma.** If the interval of any vertex \(z\) at
level \(i\) is contained in none of the circuit intervals, it
contains \(I_{X_i}\), and it can contain circuit intervals only
at levels \(i-1,i,i+1\). Consequently any vertex containing an
active interval differs in level from it by at most one.

Indeed the circuit intervals cover the circle. Every one covering
the start of \(I_z\) must cross it, giving an incoming edge.
It is therefore at level \(i-2\) or \(i-1\). The start lies
strictly between \(s_{i-2}\) and \(s_i\), since it cannot be
covered by \(I_{X_i}\). Similarly the end lies strictly between
\(e_i\) and \(e_{i+2}\). These lifts are consistent since
\(e_{i+2}<s_{i+5}\le s_{i-2+K}\). This proves the first assertion.
For the consequence, take a unit circuit through the contained
interval. In case of strict containment no interval of this
circuit can contain the larger one. Apply the first assertion.

**Lemma.** For each \(i\) there is a vertex \(H_i\) of level \(i\)
whose interval contains every active interval at that level.

To compare endpoints, use the fixed reference circuit above.
By the containment lemma every active interval at level \(i\)
either contains \(I_{X_i}\) or lies in one of the three intervals
at levels \(i-1,i,i+1\) of \(X\). In particular all have unique
lifts inside \((s_{i-2},e_{i+2})\), with start less than
\(e_{i+1}\) and end greater than \(s_{i-1}\). The lifts respect
all active unit steps. For a step from level \(i\) to \(i+1\)
the start at \(i+1\) is in this same strip of length less than
one turn, hence inside the interval at \(i\). Containment in
a neighboring level is also unambiguous. Its chosen lift lies
in \((s_{i-3},e_{i+3})\). Shifting the level \(i\) interval up
one turn puts its end past \(s_{i+6}>e_{i+3}\), and shifting it
down one turn puts its start before \(e_{i-6}<s_{i-3}\).

Take \(x\) with earliest start and \(y\) with latest end among
the active vertices at \(i\). If they overlap they are identical,
since distinct intervals with those extrema would cross at the
same level. Otherwise \(e_x<s_y\), writing subscripts by name
for these lifts. Take \(m\) the predecessor of \(y\) on a unit
circuit through \(y\) and \(n\) the successor of \(x\) on a unit
circuit through \(x\). Relative to the first circuit, \(I_x\)
must lie inside \(I_m\), since it misses \(I_y\) and starts
before the successor of \(y\). Likewise \(I_y\) lies inside
\(I_n\). Thus
\[
           s_m<s_x<s_n<e_x<s_y<e_m<e_y<e_n.
\]
There is a length-two edge \(m\to n\). Its triangle supplies
a middle vertex \(z\) at level \(i\), with
\(s_m<s_z<s_n\) and \(e_m<e_z<e_n\). It overlaps both \(x,y\)
and cannot cross either. So it contains both and serves as
\(H_i\). This argument does not require \(H_i\) itself to be
active.

## When a level cannot be skipped

An edge of length two on a circuit skips its intermediate level.
A level is compulsory if no circuit skips it.

**Proposition.** The compulsory levels correspond bijectively
to vertices with disconnected neighborhoods. Each such level
has just one active vertex. Splitting it according to the two
components of its neighborhood gives a connected graph with
a triangle basis.

Take \(x=X_i\) on a unit circuit at a compulsory level.
Its neighbors have levels \(i-2,i-1,i+1,i+2\). The only possible
edges between the incoming and outgoing groups run from level
\(i-1\) to \(i+1\). Suppose there is one. Among the neighbors
at level \(i-1\) choose \(m\) with latest end inside \(I_x\),
and at \(i+1\) choose \(n\) with earliest start there.
The original triangle at \(x\) has a common direction, so
\(e_m>s_n\) in these lifts. This gives \(m\to n\).
Same-level intervals covering the same endpoint of \(I_x\)
are nested, so
\[
             I_m\supseteq I_{X_{i-1}},\qquad
             I_n\supseteq I_{X_{i+1}}.
\]

We can reach \(m\) directly from \(X_{i-2}\) or \(X_{i-3}\).
Indeed it overlaps \(X_{i-2}\) and cannot be contained in it.
If it contains \(X_{i-2}\), it overlaps \(X_{i-3}\) and
containment in either direction is impossible. In one direction
use the containment lemma at distance two, in the other the fact
that \(X_{i-3}\) cannot contain \(X_{i-1}\).
Likewise \(n\) reaches \(X_{i+2}\) or \(X_{i+3}\).
Splice this route through \(m\to n\) into \(X\).
The endpoints of the splice are at most six steps apart,
so the resulting circuit skips \(i\), a contradiction.

Thus the neighborhood of \(x\) is disconnected. Conversely
consider **any** vertex with \(c\ge2\) neighborhood components.
Split it into one vertex per component, assigning edges to the
corresponding copies. The graph stays connected since deleting
the vertex leaves a connected graph. All triangles survive,
still independent, and the rank drops to \(t+1-(c-1)\).
So \(c=2\) and the triangles are a basis. Every circuit had
to use the vertex, since a circuit avoiding it would survive
and its filling by triangles would project back to \(Q\),
contradicting winding one modulo two. Hence its level is compulsory,
and it is the only active vertex there. This proves the proposition.

## Skipping every level

Suppose now that each level can be skipped. We claim the
vertices \(H_i\) induce the square of the \(K\)-cycle, with
cyclic word given by concatenating
\[
                         i,\ i-2\qquad(i\bmod K).
\]

Indeed \(H_i,H_{i+2}\) overlap by enlarging the ends of the
edge skipping \(i+1\). No containment is possible by applying
the containment lemma to an active interval in the smaller one.
Consecutive \(H_i,H_{i+1}\) overlap by the unit circuit. If
\(H_i\) contained \(H_{i+1}\), it would overlap \(H_{i+3}\)
by the length-two edge just proved. Neither crossing nor
containment is possible at distance three. The reverse
containment similarly fails using \(H_{i-2}\). These are all
the possible edges. The directions are forced by the levels,
so the representatives themselves give a unit circuit.
The end at \(i-2\) lies between the starts at \(i\) and \(i+1\),
giving the asserted word.

Apply the [interval condition](jones-clique-separators.md#a-necessary-interval-condition-on-the-exceptional-atom)
from the classical diagram with \(c_2=c_3=0\) at excess one.
The restriction of each support string to the representatives
is still a string of distinct letters forming a clique.
Consecutive letters in their word are alternately two and
three levels apart. Thus a string of size at least two must be
exactly one pair two levels apart. All unit edges therefore
join opposite checkerboard bits. **Odd period is impossible.**

For even period each pair \(H_i,H_{i+2}\) has equal bits,
so a support string covers it. Its two occurrences on the
representatives must be the start of \(H_{i+2}\) and the end
of \(H_i\). This forces **every length-two edge on a circuit**
to use precisely the representatives at its two levels.
For if its tail \(a\) were strictly inside \(H_i\), enlarging
the head to \(H_{i+2}\) would still give a crossing by the
containment lemma. Then the end of \(a\) would intervene in
the string, impossible since \(a\) misses \(H_i\).
The other endpoint follows by reversal.

## The coefficient bound

In the [exceptional atom](jones-clique-separators.md#where-the-short-cycles-contribute)
we can assume a four-spoke wheel occurs and every edge is in
a triangle by tests 1 and 2. By the
[period nine result](jones-period-nine.md) and its predecessors
we may take \(K=7,8\). If the neighborhoods are all connected,
every level can be skipped. This leaves \(K=8\).

Each enclosing square uses four length-two edges. All its
vertices are representatives, so there are at most two such
squares. Every induced pentagon encloses \(P\) by
[plane parity](jones-cycle-edge.md#which-cycles-need-to-be-counted).
It has two unit steps and three length-two steps. The unit steps
cannot be consecutive, since their two outer vertices would be
representatives with a length-two edge between them. So every
vertex is incident to a length-two step, and again only the
representatives occur. Up to rotation the pattern is \(1,2,1,2,2\),
giving at most eight pentagons.

For a square of zero winding we can still use the
[square estimate](jones-chord-heights.md#paying-for-the-squares).
It leaves at least 96 per wheel unused. The representative
subgraph gives eight triangles and eight diamonds, one diamond
per unit edge. With \(q\) the diamond count and \(W\ge1\) the
wheel count this gives
\[
 R_{60}(Q)\le 60\cdot2+30\cdot8-96W
          \le264<336\le48+6t+30q .
\]
This suffices by the [upper rank reduction](jones-clique-separators.md#where-the-short-cycles-contribute).
Each part of that reduction continues to apply to the fourth
test, since it includes triangle independence.

## Examples

The square of the eight-cycle attains both bounds on enclosing
cycles. For a classical example concatenate the four letters
\[
            (8+i),\quad i,\quad (i-2)\bmod8,\quad(8+i)
                   \qquad(0\le i<8)
\]
and use the [pair replacement](jones-sparse-cycles.md#examples-in-every-order-from-four-on)
on \(0,\ldots,7\) with internal bits zero and six negatives each.
Give the pairs alternating checkerboard bits and each remaining
letter the bit opposite to its neighbors among the pairs.
This 72-crossing diagram gives
\[
                  V(e^h)=1+132h^4+360h^5+O(h^6).
\]
Its neighborhoods are forests. Duplicating one chord in the
representative word gives a circle graph with wheels and connected
neighborhoods. Its two alternatives on a length-two edge prevent
the required clique supports. Interchanging the start of 1 and
the end of \(K-1\) in the original representative word removes
precisely the edge skipping zero. Now the two copies of zero
after splitting are the terminals of a path with all its
distance-two edges added.

The [checks](../scripts/jones-common-levels.py) reconstruct the
circuits from the uncovered region, compare skipped levels with
neighborhood components and verify the examples.

~~~sh
python3 -S scripts/jones-common-levels.py
~~~
