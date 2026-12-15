# Jones detection with seven distinct crossing labels

**Theorem (paper argument with a finite coefficient check).** In
any knot diagram, form the binary interlacement matrix from the
order in which the knot visits the crossings. If it has at most
**seven distinct nonzero rows**, then Jones polynomial one implies
the knot is trivial. The number of crossings in each row class
is unrestricted.

Together with [detection through canonical genus two](jones-genus-two-cover.md)
this forces any counterexample to have **rank at least six and
at least eight distinct nonzero rows** in every diagram, including
after [geometric erasures](jones-seifert-flow.md#simplifying-the-actual-knot).

The main device here is to compare two coefficients that can
only be canceled by **bounded sums of positive lengths**. This
avoids solving the full system of affine collisions. In the
last projection there are seven independent lengths before
specifying signs and parities. The comparison forces local
diagram moves or a single family with one free even length.

## Reduction to one projection

Use the [gathering argument](jones-six-labels.md#compressing-a-projection).
Erase zero rows and equal rows of opposite signs. Gather each
remaining label into one signed antiparallel twist string.
The number of labels cannot increase. At most six labels are
already covered by the [six-label theorem](jones-six-labels.md).
Rank is even, and at most the number of labels. Rank at most
four is covered by the [canonical genus theorem](jones-genus-two-cover.md).
Thus assume seven boxes and rank six. The oriented state \(E\)
of the skeleton has \(s=7+1-6=2\) circles.

The four-valent skeleton has 14 edges and nine faces. One
checkerboard color occurs on at least five faces, whose
degrees sum to 14. There is a monogon or bigon. A monogon
splits off a rational closure, leaving at most six original
twist boxes. Use the connected sum and unit arguments from
[the small projection proof](jones-six-labels.md#why-only-the-octahedron-needs-a-new-argument).
A bigon merges two tangles. If the result has a monogon
or bigon, further reductions give an arborescent closure or
a connected sum of them. Otherwise it is the octahedron.
Undoing the bigon merger replaces one checkerboard edge
by two parallel edges or two in series. Choosing the dual
if needed, we have \(K_4\) with edge 01 doubled.

Use the following fixed indices.

| Index | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Edge | 01 | 01 | 02 | 03 | 12 | 13 | 23 |

Write \(S\) for the subset at which the oriented smoothing
selects the black edge, and use \(\sum_{i\in S}2^i\) to
encode it. The boundary count of a spanning black subgraph
is \(b(L)=2k(L)-4+|L|\), with isolated vertices counted in
\(k(L)\). We need \(b(S)=2\). Three independent exchanges
are available for the calculation, swapping vertices 0 and
1, swapping 2 and 3, and exchanging the two copies of 01.
These preserve the component formula. The diagram conclusions
below also allow both orders of the two parallel boxes.

## Determining the parities

In the two-circle graph of the \(E\) state let \(C\) consist
of the edges joining its two circles. These are precisely
the indices with \(b(S\triangle\{i\})=1\), since switching
one smoothing merges two circles or splits one. We have
\(|C|\ge3\), as a single joining edge would be a bridge
and two would have equal labels. Each loop has even length.
All lengths on \(C\) have a common parity since each pair
gives an even cycle after expanding the strings.

Here is a small test for knothood using the two forms in
[the Seifert formula](jones-seifert-flow.md). Take as binary
cycle basis the loops and the pairs formed with one fixed
edge of \(C\). For \(T\) a set of strings put
\[
             h(T)=(|T|-2+b(S\triangle T))/2 .
\]
This is the exponent in the state formula. It follows either
by the two-matching expansion at a whole box or by using the
other smoothing on every crossing of the selected strings
and the oriented smoothing elsewhere. The internal oriented
circles in the omitted strings cancel their extra loop
denominators.

For two distinct basis cycles \(u,v\) their union supports
exactly their two-dimensional span. Thus
\(\Omega(u,v)=2-h(u\cup v)\) by the restricted rank formula.
To recover \(J\), add the parity of the signed length on the
shared edge, if any. Both forms have zero diagonal. Keep only
nonsingular \(J\), necessary for a knot. The first two columns
of the table below give the nine possibilities after these
tests. A dash means all lengths are even.

As an independent check, the script pairs the four ports of
each medial vertex and traces the actual circuits. It verifies
all 128 smoothing counts and recomputes the allowed parities
before taking symmetries. Odd boxes join opposite ports and
even boxes use the matching other than \(E\). In a one-component
trace the two ends of each \(E\) pair must have opposite
orientations.

## Extreme coefficients from opposite ends

Set \(X=-t,\ D=2-X-X^{-1}\), \(Q_j=1+D+\cdots+D^{j-1}\),
\(Q_0=0\). For the seven nonzero signed lengths \(m_i\), put
\(x_i=X^{m_i}\). The polynomial whose vanishing we want is
\[
 \frac{D^3(V-1)}{D-1}
  = -Q_3+\sum_T Q_{h(T)}
       \prod_{i\in T} x_i \prod_{i\notin T}(1-x_i).               \tag{1}
\]
Indeed the state weights sum to one. The checker expands (1)
as a multiaffine expression by taking successive subset
differences of the \(Q_{h(T)}\).

Fix the signs up to mirroring, taking edge 6 positive. Put
\(a_i=|m_i|>0\). Multiply (1) by \(X^{\sum_{m_i<0}a_i}\).
On each negative index this toggles membership of that index
in each monomial. After substituting any lengths already fixed
and collecting like terms we have
\[
                   \sum_{Z\subseteq F} p_Z(X) X^{a(Z)}=0,
       \qquad a(Z)=\sum_{i\in Z}a_i,                            \tag{2}
\]
where \(F\) is the set of free indices. Maintain lower bounds
\(l_i\) of the required parity, initially one or two.

* If \(p_\varnothing\ne0\), take its lowest degree \(h\).
  Some opposite-sign term \(cX^k\) in \(p_Z\) for a nonempty
  \(Z\) must satisfy \(a(Z)=h-k\).
* If \(p_F\ne0\), take its highest degree \(h\).
  Some opposite-sign term \(cX^k\) in \(p_Z\) for \(Z\ne F\)
  must satisfy \(a(F\setminus Z)=k-h\).

In either case the proposed right side for \(a(B)\) must be
at least \(\sum_{i\in B}l_i\) and differ from it by an even
integer. An empty list of options disproves (2). Otherwise
choose one index \(i\) occurring in a surviving option and
split into \(a_i=l_i\) or \(a_i\ge l_i+2\). In the first
branch substitute, in the second raise the lower bound.
This split covers every value, including arbitrarily large ones.

At fixed \(F\) each raise decreases the slack of some option,
and cannot introduce new options. Each substitution decreases
\(|F|\). Two difficulties could in principle prevent a proof.
Both endpoint polynomials could vanish, or the whole expression
could vanish before we have a geometric conclusion. The
[checker](../scripts/jones-seven-labels.py) explicitly requires
that neither occurs. It stops a branch as soon as the fixed
entries suffice for one of the three diagram arguments below.

~~~sh
python3 -S scripts/jones-seven-labels.py
~~~

| \(S\) | Odd indices | Excluded | Bigon | Slide | Exceptional |
| ---: | --- | ---: | ---: | ---: | ---: |
| 5 | 356 | 127 | 0 | 46 | 0 |
| 24 | 01256 | 127 | 14 | 18 | 4 |
| 29 | – | 64 | 0 | 0 | 0 |
| 29 | 024 | 119 | 0 | 16 | 0 |
| 68 | 0145 | 153 | 17 | 18 | 0 |
| 77 | – | 70 | 0 | 0 | 0 |
| 77 | 236 | 119 | 0 | 49 | 0 |
| 89 | – | 64 | 0 | 0 | 0 |
| 89 | 0346 | 113 | 0 | 17 | 4 |

The counts are terminal sign and inequality cases. They do
not count knots. The elimination uses no bound on crossings.

## The diagram conclusions

**Bigon.** Both parallel boxes are single crossings of opposite
writhe and the same smoothing color. The two crossings cancel
by Reidemeister II. At most five boxes remain.

**Slide.** Among indices 2 through 6 there are two incident
edges with singleton crossings of opposite writhe and the
same smoothing color. Join the two parallel boxes as one
arborescent tangle. The two singletons are adjacent in the
octahedron, so the [triangle slide](jones-six-labels.md#why-only-the-octahedron-needs-a-new-argument)
gives an arborescent diagram. In both cases use
[arborescent detection](jones-arborescent-curvature.md).

**Exceptional.** Up to simultaneous sign reversal the two
patterns of signed lengths are
\[
\begin{array}{c|rrrrrrr}
 S &0&1&2&3&4&5&6\\ \hline
 24&1&1&-1&-2&k&-1&3\\
 89&1&2&-2&-1&-1&k&3
\end{array}
\]
where \(k\) is any nonzero even integer. For 24 one can also
exchange indices 3 and 4, and for 89 indices 2 and 5. These
exchanges follow by simultaneously swapping 0 with 1 and
2 with 3 in the tetrahedron. We allow either parallel order.
The checker verifies that (1) vanishes identically in the
remaining weight in both rows. A topological argument is
essential here.

To identify the two diagrams use signed rational tangle
coordinates along the black graph edges. A unit Tait sign is
assigned by writhe for the black-selected smoothing and by
negative writhe for the other, up to reversing all signs.
Take parallel crossings as integer twists. A box of length
\(m\) represents \(m\) when selected and \(-1/m\) otherwise.
Indeed the \(|m|-1\) extra oriented circles come from the
strips between parallel selected edges, or the internal
vertices of a series path of unselected edges. The latter
box is a quarter turn of an integer box. Exchanging colors
takes the negative reciprocal. We use only integral additions
and quarter turns of rational tangles, as in the
[rational tangle conventions](jones-arborescent-curvature.md#bracket-coordinates-at-determinant-one).

Combining the first two boxes gives \(-2\) for 24 and
\(1-1/2=1/2\) for 89. In the latter sum the integral twist
can be at either end. In edge order \(01,02,03,12,13,23\)
the resulting tetrahedra have weights
\[
 \begin{split}
 24&:\quad (-2,1,-2,k,1,-1/3),\\
 89&:\quad (1/2,1/2,-1,-1,-1/k,3).
 \end{split}
\]
Dualize the second tetrahedron. Naming each face by its
missing vertex takes an edge to the complementary pair, so
the new tuple is \((-1/3,k,1,1,-2,-2)\). The vertex
relabeling \(0,1,2,3\mapsto2,3,1,0\) gives the first tuple.

## A short group proof for the exceptional family

Use [the branched cover presentation](jones-genus-two-cover.md#a-presentation-using-five-regions)
on the first tetrahedron, treating the edge of weight \(-1/3\)
as three edges of weight \(-1\) in series. This version
follows also by taking one crossing per band before combining
consecutive powers. The dual has three parallel edges for
this path, whose band generators agree in Brunner's connectivity
graph. Equivalently, the relations at the two new degree-two
vertices equate the successive differences. Put \(x_0=1\)
and use \(x,y,z\) for the other three region generators.
Write \(w\) for the common forward difference along the path
from 2 to 3, so \(w^3=y^{-1}z\). The extra region generators
are recovered successively from \(y,w\).

Take cyclic orders at vertices 0, 1, 2, 3 to be \(123,032,013,021\).
At vertex 0 we have \(x^{-2}y z^{-2}=1\), and at vertex 3
we have \(z^2 w z^{-1} x=1\). Thus
\[
          y=x^2z^2,\qquad w=z^{-2}x^{-1}z,\qquad
          w^3=z^{-2}x^{-2}z=wzw .
\]
Cancel to get \(z=w\). Then \(x=z^{-2}\) and \(y=x\).
The relation at vertex 1 is
\(x^2(x^{-1}z)(x^{-1}y)^k=1\), which now gives \(z=1\).
Every generator is trivial. The [branched cover criterion](jones-genus-two-cover.md#from-cyclicity-to-the-unknot)
finishes the proof. Only this last diagram argument and the
earlier topological reductions are needed in addition to the
symbolic check. No formal verification of the full theorem
is claimed.
