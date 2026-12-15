# Jones detection with at most six distinct crossing labels

**Theorem (paper proof with exact Laurent identities).** Take any
oriented knot diagram. Record the crossing names in order on
one trip around the knot. In its binary interlacement matrix
a row records the names alternating with that crossing. If
there are **at most six distinct nonzero rows**, then
\(V_K(t)=1\) implies \(K\) is the unknot.

The number of occurrences of each row, the signs and the
total crossing number are unrestricted. The test applies
also after any [geometric erasures](jones-seifert-flow.md#simplifying-the-actual-knot).
The [seven-label extension](jones-seven-labels.md) improves
the necessary minimum to eight in every diagram. The bound
counts distinct rows. Their binary rank can be smaller.

We use the [arborescent detection theorem](jones-arborescent-curvature.md)
for closures obtained by tree operations on rational tangles.
The new case is an octahedral projection with six arbitrary
antiparallel twist boxes. The two polynomial factorizations
for this projection can be checked directly from its checkerboard
graph. We give [a short exact check](../scripts/jones-octahedron.py)
with independent variables. There is no enumeration of twist
lengths.

## Compressing a projection

The [binary formula and co-core pairing](jones-seifert-flow.md)
identify the distinct rows with the distinct edge covectors
of the cycle space of the Seifert graph. The row rank is
\(2g\), twice the genus of the diagram's Seifert surface.

Erase isolated names and opposite-sign equal rows until neither
is possible. Restricting the rows cannot increase the number
of different nonzero rows. Equal remaining rows have the same
sign. Gather them into strings of antiparallel crossings, one
string per class. Here are details of this use of the slide.

* For equal rows the cyclic word has the form \(aP aQ bR bS\).
  The two-tangle on \(P,R\) can be turned through a half turn,
  sliding the crossing \(a\) to \(b\). Instead of a cancellation
  we now have a two-crossing string. Its two passages are in
  reverse order. The new word, up to naming the two members,
  is \(P Q a b R b a S\). The other names retain their order
  along the oriented arcs. Both relocated names have the old
  row of \(b\) on the other names, hence no row relation
  changes.
* One may equally move a single remaining crossing to the end
  of an already gathered string. Use the crossing at its outer
  end and keep the rest of the string on the same side of the
  tangle boundary. Equivalently take the whole string as
  the lower box in the slide. Other gathered strings are
  carried intact. Indeed their bigon chains connect their
  vertices away from the two chosen ends, so each lies on
  just one side of the separating circle. A rotation carries
  a string to another string of the same signed length.
  This proves simultaneous gathering by induction.

In the resulting skeleton each box is a rational tangle of
nonzero signed length \(m_i\). There is an oriented smoothing
\(E_i\) joining the adjacent opposite ends at each end of
the string, and the other matching \(I_i\). The normalized
contribution is
\[
             x_i I_i+(1-x_i)E_i/\delta,\qquad
             x_i=X^{m_i},\quad X=-t,\quad
             \delta=-A^2-A^{-2},\quad t=A^{-4}.
\]
This follows by multiplying the orthogonal idempotents of the
[one-crossing formula](jones-seifert-flow.md#the-formula).
It includes even strings. Replacing the whole string by \(E_i\)
accounts for all the exterior oriented smoothings. In the
expanded diagram the string also has \(|m_i|-1\) internal
Seifert circles. Thus if there are \(k\) boxes and \(s\)
circles in the \(E\) state of the skeleton, then
\(2g=k+1-s\). The graph on these \(s\) circles with one band
per box is the Seifert graph with the internal degree-two
vertices suppressed. Its cycles give the same label data.

## Why only the octahedron needs a new argument

Collapse the tangle disks to vertices of a plane four-valent
graph. An empty bigon between distinct vertices allows the
two tangles to be joined by a sum up to rotations, reducing
the vertex count by one. An empty monogon caps a pair of ends
of one tangle. This splits off a connected summand given by
a rational closure of that tangle, and the residual strand
can be straightened. Knothood excludes any extra closed
component. In the small terminal cases a loop alone is an
unknot and a single tangle with its remaining ends paired
outside has a rational closure. These reductions preserve
the description by arborescent tangles and connected sums.
For a connected sum with Jones polynomial one, each factor
has polynomial one by [the unit argument](jones-singleton-cut-unit-factors.md).

With \(k\le6\) vertices there are \(2k\) edges and \(k+2\)
faces. Without a monogon or bigon, \(4k\ge3(k+2)\), so
\(k=6\) and every face is triangular. A loop would bound a
monogon: its other two incident ends lie on the same side
by even valence and connectivity. Parallel edges in the
triangulation are also impossible. If two form a separating
two-edge circle with no empty side, each endpoint has one
further edge on each side, since each side must contain
triangles incident to both boundary edges. On one side
both triangles must then have the same third vertex and
the same two additional edges. That vertex would have degree
two. Three or more parallel edges would already force an
empty sector or more than four edges at an endpoint.
A simple four-regular graph on six vertices is the complement
of three disjoint edges, the octahedron. Its triangular faces
are the eight triples choosing one vertex from each opposite
pair. Its checkerboard graph is \(K_4\).

We will use one more local fact. If two adjacent octahedral
vertices are singleton crossings of opposite writhe with
their \(E\) smoothings selecting the **same checkerboard
color**, their common edge passes over at both ends or under
at both ends. Indeed with a fixed black selection, the two
ratios of selected to unselected bracket coefficients are
reciprocal, since the writhe signs differ and the oriented
choices have the same color. Equal ratios give alternating
over and under along the common edge, as seen by keeping
the black region on the same side along it. Reciprocal
ratios reverse one of these ends.

The two crossings then slide across the tangle at the third
corner of a triangular face. This is just redrawing the
overpass or underpass on the opposite side of that disk.
The underlying triangle move of the medial graph performs
a star-triangle change on a checkerboard graph, using the
dual if needed. On \(K_4\) this replaces a degree-three
vertex by a triangle parallel to the three existing edges.
Thus there is an empty bigon, reducing to the previous
arborescent case. The third tangle is carried as a disk,
with no condition on its twist length.

## Possible oriented states

Use \(S\) for the subset of \(K_4\) edges at which \(E\)
selects the black edge. For any state \(L\) of selected
black edges the circle count is
\[
          b(L)=2k(L)-4+|L|,
\]
where \(k(L)\) counts components of the spanning subgraph
including isolated vertices. This is Euler characteristic
of its planar regular neighborhood. Thus \(s=b(S)\) is
odd. Exchange colors if necessary, giving \(|S|=1\) or
3. If three selected edges form a tree, \(s=1\), so
\(2g=6\). The six labels are independent with nonzero totals,
and the [independent-label theorem](jones-independent-labels.md)
excludes Jones one. In all remaining cases \(s=3,\ g=2\).

Let \(Y=X+X^{-1},\ D=2-Y\). For \(T\) the set of boxes
using \(I\) the circle count is \(b(S\triangle T)\), so
\[
 \begin{split}
 R&=D^2(V_K-1)\\
  &= -D^2+\sum_{T\subseteq E(K_4)}
       D^{(|T|-3+b(S\triangle T))/2}
             \prod_{i\in T} x_i \prod_{i\notin T}(1-x_i).
                                                                    \tag{1}
 \end{split}
\]
The exponents include the loop denominators and follow also
by factoring out \(\delta^4\) in the bracket expansion. We use
the odd Laurent powers in
\[
                   (2+Y)(1+Y)R .
\]
Below \(\operatorname{odd}\) keeps just these powers. This
choice clears the two factors \(D,D-1\) up to even multiples,
since \((2+Y)D=4-Y^2\) and \((1+Y)(D-1)=1-Y^2\).

## A selected triangle

The two triples of edges are the triangle and the complementary
star. The triangle has an inner and an outer boundary circle
in the black neighborhood, and the isolated fourth vertex
has its own circle. Thus the compressed Seifert graph consists
of two bundles of three edges, each between a pair of circles,
with one circle shared. Each triple has a common parity of
signed lengths, since any pair in that bundle is an even
cycle in the expanded Seifert graph.

The two triples cannot both be odd. Otherwise every box has
the through-crossing pairing, and the octahedral shadow has
three components. For instance its six vertices are the edges
of \(K_4\), and each opposite-edge circuit in the octahedron
uses the four edges of one of the three four-cycles of \(K_4\).
The opposite-edge circuits here can also be seen as the
three equatorial squares of a regular octahedron.

For each triple with weights \(A,B,C\) (powers of \(X\))
define
\[
        T=1-AB-BC-CA+KABC,\qquad
        K=\begin{cases}Y&\text{odd triple},\\2&\text{even triple}.\end{cases}
\]
With the two resulting expressions \(T_1,T_2\), expansion
of (1) gives
\[
            \operatorname{odd}((2+Y)(1+Y)R)
                        =-Y(1-Y^2)T_1T_2 .                       \tag{2}
\]
This and the next two identities have exact coefficient
checks below. For \(V=1\) a triple must have \(T=0\).
Dividing by \(ABC\) and comparing monomials with multiplicity
shows that its three lengths are their sum together with
\(1,-1\) for an odd triple or \(0,0\) for an even triple.
The latter is impossible. The two opposite singleton crossings
in the former case are adjacent vertices of the octahedron,
since the edges of either triple are pairwise incident in
\(K_4\). They select the same color. The triangle slide
finishes this case.

## A single selected edge

Label the four checkerboard vertices \(0,1,2,3\). Use the
following names for the lengths and their weights, reserving
\(D\) for the loop square.

| Edge | 02 | 12 | 03 | 13 | 23 | 01 (selected) |
| --- | --- | --- | --- | --- | --- | --- |
| Length | \(a\) | \(b\) | \(d\) | \(e\) | \(c\) | \(h\) |
| Weight | \(A\) | \(B\) | \(U\) | \(W\) | \(C\) | \(H\) |

The two vertices 0 and 1 belong to one disk of the black
neighborhood. In the compressed Seifert graph merge them
and keep edge 01 as a loop on the merged vertex. The other
five edges retain the indicated ends. Hence \(h\) is even,
\(a,b\) have a common parity \(\alpha\), \(d,e\) a common
parity \(\beta\), and \(c\) has parity \(\alpha+\beta\).

In fact \(\alpha+\beta=1\) in the binary field. Here is a
check using the two forms from the Seifert formula. Take as
cycle basis the pairs \(ab,de\), the triangle \(adc\) and the
loop \(h\). The untwisted form \(\Omega\) is zero on the
first three cycles, since that part is the plane graph with
edge 01 contracted. The loop \(h\) pairs to one with each of
the first two cycles and to zero with the third. Its ends
on the merged disk separate the old 0 ends from the old 1
ends, so the first two pairs alternate with it and the
third, using both 0 ends, does not. This description uses
the disk for the boundary of the regular neighborhood of
edge 01, with the two feet of its complementary band on
the two sides of the edge. Restoring the band twists adds
the shared edge counts mod two, giving
\[
                 J=\begin{pmatrix}
                    0&0&\alpha&1\\
                    0&0&\beta&1\\
                    \alpha&\beta&0&0\\
                    1&1&0&0
                  \end{pmatrix}.
\]
It is nondegenerate for a knot. Exchanging 2 and 3 if
necessary, \(a,b,c\) are odd and \(d,e,h\) are even.

The odd powers of (1) now give
\[
 \operatorname{odd}((2+Y)(1+Y)R)
  =Y(1-Y^2)(H-1)
   \big((1-AB)(1-UW)+(U+W-2UW)C(YAB-A-B)\big).                 \tag{3}
\]
Since \(h\ne0\), Jones one forces the large parenthesis to
vanish. We claim this implies \(a+b=0\) and \(|a|=1\).

First suppose \(a+b\ne0\). Then
\[
       X^c\frac{Y-X^{-a}-X^{-b}}{1-X^{-a-b}}
                       = \frac{1-UW}{U+W-2UW}.                   \tag{4}
\]
The right denominator cannot vanish identically, since
\(U^{-1}+W^{-1}=2\) would force both lengths zero.
If \(d+e=0\), the left numerator must vanish, which would
give \(a+b=0\). If \(d,e\) are both positive, the right side
tends to \(1/2\) at positive infinity. If both negative, it
does so at zero. Neither is possible, because any finite
nonzero limit of the left side there is an integer by the
unit extreme coefficients of its denominator.

Thus \(d,e\) are opposite in sign, with nonzero sum.
The right side tends to zero at both zero and positive
infinity, with opposite signs near these ends. Indeed the
dominant denominator term at either end is the divergent
one of \(U,W\), positive and larger in magnitude than \(UW\).
If \(a,b\) have the same sign the left side is positive
near both ends. For positive \(a,b\) this follows by direct
comparison of the extreme powers, and negative \(a,b\)
follow by inverting \(X\) in the fraction. If \(a,b\)
have opposite signs, the span of \(Y-X^{-a}-X^{-b}\)
is at least \(|a+b|\). With both magnitudes greater than
one the span is \(|a|+|b|\); cancellation of a unit endpoint
gives span exactly \(|a+b|\). The numerator in (4) therefore
cannot fit strictly between the extreme degrees of its
denominator, as vanishing at both ends requires. This
contradiction proves \(a+b=0\).

Now (3) reduces to the vanishing of
\((U+W-2UW) C(Y-A-A^{-1})\), so in fact \(|a|=1\)
immediately. The two opposite singleton crossings \(a,b\)
are adjacent and have the same selected color. Apply the
triangle slide as before.

## Coefficient checks

~~~sh
python3 -S scripts/jones-octahedron.py
~~~

The [script](../scripts/jones-octahedron.py) uses a Laurent
ring with seven independent variables. It forms (1) by
component counts on \(K_4\). To keep the odd part, give \(X\)
degree one modulo two and each box variable its indicated
parity. It checks (2) for the three allowed parity patterns
and (3) for the single-edge pattern. Thus the identities
hold on every substitution of the specified parities. It also
traces endpoints in the medial projection, checking the possible
parities independently of the intersection-form calculation.

As a further check, when \(b=-a,\ e=-d\), put \(S_j=X^j+X^{-j}\).
The full expression simplifies to
\[
 R=(D-1)C\big((1-H)(S_a-Y)(S_d-Y)+HD(S_{a+d}-Y)\big).
\]
Its order-four term at \(X=1\) forces \(|a+d|=1\) for Jones
one. The remaining product then forces \(|a|=1\) since
\(d\) is even and \(h\ne0\). The script checks this full
identity too. The odd part (3) already suffices for the
proof above.
