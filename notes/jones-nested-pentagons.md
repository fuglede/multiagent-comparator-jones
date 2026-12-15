# Nested angular intervals for pentagons

**Theorem (paper).** The period ten case of the
[chord period obstruction](jones-chord-period.md) satisfies
\(c_5-6c_4<0\) on the connected interlacement summand under
consideration. Thus in the sign class where each negative
crossing interlaces just two crossings, both positive, any
counterexample with independent triangles on the neighborhood
pairs needs period **7, 8 or 9**. The
[repeated square argument](jones-period-nine.md) further
excludes nine.

The hypotheses used below are those of the exceptional atom \(Q\)
in the [clique separator reduction](jones-clique-separators.md).
It contains a wheel, has no clique separator, and all its edges
lie in triangles. The \(t\) triangles are independent with cycle
rank \(t+1\). We assume \(c_2=c_3=0\) in the original summand,
so the original plane parity test applies with clique supports
on \(Q\). Use \(q\) for the number of diamonds in \(Q\).

## A nesting lemma

Take the point \(P\), angular intervals and levels of the
[period theorem](jones-chord-period.md#the-period-when-one-region-remains).
Consider a fixed list of five levels around the period, with
gaps one or two and no two consecutive unit gaps, including
across the end of the list. We use indices modulo five for the
positions in this list. Suppose some enclosing induced pentagon
visits these levels. For each position take all chords that
occur there on **some** such pentagon.

**Lemma.** In each position the angular intervals of these
chords are totally ordered by containment. Enlarging one of
them within its position in a pentagon always gives another
pentagon on the same list. Moreover, there are two consecutive
positions in which only one chord is possible.

**Proof.** Two chords from different positions can interlace
only at consecutive positions. Indeed a gap of at least two
steps of the list in either direction has total length at least
three, whereas edges have length one or two. Between consecutive
positions any interlacement is directed forward. Two chords
from the same position cannot interlace.

Write \(J_0,\ldots,J_4\) for the angular intervals of one such
pentagon. They cover the circle in order. Intervals belonging
to nonconsecutive sides are disjoint, since they are the
short arcs in the restricted word. Consecutive intervals
overlap properly, with starts and ends in positive order.

Take an interval \(I\) from position \(i\) of another pentagon.
First assume \(I\) is not contained in any \(J_j\). Its start
is covered by at least one \(J_j\). Each such interval must end
inside \(I\), since \(I\) is not contained in it. The two
intervals thus alternate at their ends, and the crossing is
directed from \(J_j\) to \(I\). This forces \(j=i-1\).
Likewise the end of \(I\) lies in \(J_{i+1}\) alone. Therefore
\(I\) contains precisely \(J_i\) among the five whole intervals.
Indeed it starts in the exclusive part of \(J_{i-1}\) and ends
in the exclusive part of \(J_{i+1}\).

If \(I\) is properly contained in \(J_j\), apply the preceding
argument to \(J_j\) and the pentagon of \(I\). No interval
of the latter can contain \(J_j\), since intervals of one
pentagon do not contain each other. Thus \(j=i\). Equality
of intervals is just a common chord. This proves the claimed
nesting, and also excludes containment between different
positions.

Hence enlarging a chord preserves both overlaps with its
neighbors. Since containment is excluded, these remain
crossings. No nonconsecutive crossing can be added. In
particular all the largest intervals form a pentagon.

Two consecutive vertices \(x,y\) of that pentagon have
equal checkerboard bits by oddness. By
[plane parity](jones-chord-heights.md#plane-parity-on-the-original-diagram)
some support on the atom contains both. The
[interval condition](jones-clique-separators.md#a-necessary-interval-condition-on-the-exceptional-atom)
makes this a consecutive string of two or three letters
forming a clique. Its restriction to the pentagon consists
of \(x,y\) alone. On the pentagon there is just one such
consecutive pair of occurrences, the start of \(y\) followed
by the end of \(x\), bounding the overlap of their intervals.

If a smaller \(x'\) could occur in place of \(x\), its interval
would still overlap the largest \(y\) by enlargement at \(y\).
The end of \(x'\) would therefore intervene in the string
between the start of \(y\) and the end of \(x\). This is
impossible since \(x'\) is nonadjacent to \(x\). Likewise
a smaller \(y'\) would have its start in this string. This
proves the lemma.

## Counting by the middle vertex

Let \(K=10\). All induced pentagons enclose \(P\), since a
pentagon in the triangle span is excluded by
[the support argument](jones-cycle-edge.md#which-cycles-need-to-be-counted).
Each goes around either the five even or the five odd levels
by steps of length two. For either list that occurs, take the
two fixed consecutive chords \(u,v\) from the lemma. Write each
pentagon in the order
\[
                            u,v,a,b,c .
\]
For a given middle vertex \(b\), write \(l_b,r_b\) for the
numbers of choices of \(a,c\) in pentagons through it.
The number of pentagons is at most \(l_b r_b\), and
\[
            30l_b r_b\le 15(l_b+r_b)+
                     30\left(\binom{l_b}2+\binom{r_b}2\right).   \tag{1}
\]
This is the square of the difference inequality.

The linear terms count distinct length-two edges at \(b\).
They are distinct across the two lists since their levels have
different parities. Every length-two edge belongs to a triangle
and every triangle contains just one such edge, so their total
number is at most \(t\).

Each pair of choices for \(a\) gives the induced square
\(v,a,b,a'\), and likewise for \(c\) with \(u\). There is no
diagonal between choices at the same level, nor between \(v,b\)
or \(u,b\) since their levels are four apart. These squares
are all distinct. Their repeated level identifies the side
and the list, and the level opposite the fixed edge of the
list identifies \(b\). Thus with \(s_j\) counting induced
cycles of length \(j\) in the atom we have
\[
                         30s_5\le 15t+30s_4 .                    \tag{2}
\]

## Finishing the estimate

Here \(2q\ge t\). Indeed every triangle shares at least one
edge with another triangle. Otherwise deleting the three
vertices of such a triangle leaves a connected graph by absence
of a clique separator. Each of the three vertices has a neighbor
in that remainder, since deleting the other two vertices also
leaves a connected graph. Consequently deleting just the three
edges leaves a connected graph. It has rank \(t-2\) yet contains
\(t-1\) independent triangles, a contradiction. Each diamond
accounts for two incidences of a triangle with another one
sharing an edge, proving the bound.

Every square is in the triangle span since its total possible
length is at most eight. Each thus has two forward edges and
the [square argument](jones-chord-heights.md#paying-for-the-squares)
applies. In the five-vertex score with square weight 60 it
leaves a saving of 36 per square. Using (2),
\[
         R_{60}(Q)\le30s_5-36s_4\le15t-6s_4
                          <48+6t+30q .
\]
The [upper rank reduction](jones-clique-separators.md#where-the-short-cycles-contribute)
now proves the theorem.

The diagram checker can use the period before taking the atom.
Indeed, if the exceptional atom has an edge outside its triangles,
the cycle edge argument already applies. Otherwise an induced
cycle in the atom outside its triangle span remains outside the
span in the whole graph. In a clique gluing, any contribution
from the other side to a cycle on this side would have boundary
supported on the separating clique, hence zero or the triangle
on that clique. Thus this same induced cycle computes the period
in both graphs by (2) of the period theorem. Its cyclic triangle
directions agree by absence of \(K_4\).

## A classical example

Begin with the cyclic word below.

~~~text
11 0 8 9 11 12 1 10 12 13 2 0 13 14 3 1 14 15 4 2 15
16 10 3 16 17 5 6 4 17 7 5 18 8 6 18 9 7
~~~

Use the [pair replacement](jones-sparse-cycles.md#examples-in-every-order-from-four-on)
on 0 through 10, with internal bits zero and negative multiplicities
\[
                    (8,6,6,6,8,3,6,4,6,3,6).
\]
Give the pairs checkerboard bits \(0,1,0,1,0,0,0,1,0,0,1\)
respectively. The other letters are positive, and each outside
letter or negative crossing has bit opposite to the pairs it sees.

The 92-crossing diagram has a single atom on pairs, with
\(t=11,\ \rho=12,\ K=10\) and a wheel. Its two pentagons are
\(0,2,4,6,8\) and \(0,10,4,6,8\), giving the square
\(0,2,4,10\). The expansion obtained from the coefficient
formulas is
\[
                     V(e^h)=1+192h^4-222h^5+O(h^6).
\]
The [checker](../scripts/jones-nested-pentagons.py) verifies the
example and checks nesting on the circle graphs obtained by
duplicating a chord of the period nine and ten strips.
[Lean](../Proofs/JonesNestedPentagons.lean) checks the numerical
steps. The geometry and application to the Jones polynomial
are paper proofs.

~~~sh
python3 -S scripts/jones-nested-pentagons.py
lean Proofs/JonesNestedPentagons.lean
~~~
