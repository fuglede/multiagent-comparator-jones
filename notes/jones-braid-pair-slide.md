# Geometric transfer for the forced pair in a braid diagram

In the [one missing dimension theorem](jones-braid-defect-one.md)
the pair \(i,j\) of opposite rates admits a stronger conclusion.
**The twist change can be transferred by isotopy**, with all
other moving weights arbitrary and the fixed weights as in
the theorem. Thus the two rates can be dropped from the
family of knots itself.

This is a paper proof for a usual braid projection with odd
antiparallel twist boxes at its crossings. It uses the geometry
of that projection in addition to the polynomial argument.
In particular it does not infer isotopy from equality of Jones
coefficients.

## Conventions and two crossing slides

View braid time as cyclic, with the Seifert circles in a row.
A signed odd box is a single crossing with any integral
number of antiparallel full twists. These twists may be
placed at the adjacent ends following either one of the two
Seifert circles. This is the same horizontal string of
crossings, read from either end. Translating a full twist
along two strands with opposite orientations adds as much
signed writhe at one site as it removes at the other.

Use the zero-diagonal interlacement matrix \(A\) of the
**base**, drawing only one crossing per box. Recall
[the two-tangle slide](jones-seifert-flow.md#simplifying-the-actual-knot).
Two equal rows allow arbitrary transfer of even writhe
increments between their boxes, or both sites are nugatory
if the rows are zero. This applies with all other odd boxes
present, since each just expands a crossing inside one of
the tangles. Opposite singleton signs at equal rows allow
deletion of the two names.

We also need the following variant. Suppose the rows of two
opposite singleton crossings \(a,b\) differ **exactly in
positions \(a,b\)**. Their names alternate, so the cyclic
word is
\[
                        aP bQ aR bS .
\]
Equality elsewhere says that every other name lies in
\(P,R\) or in \(Q,S\). There is at least one other name
alternating with \(a\), since a chord of a plane knot diagram
has even interlacement degree. For the latter fact, separate
at that crossing by the oriented smoothing. The two closed
curves have even mutual intersection number on the sphere.
Consequently \(P,R\) intersect or \(Q,S\) intersect. Relabel
so that \(P,R\) intersect. As in the original slide, their
connected projection can be enclosed as a two-tangle with
\(a,b\) at opposite ends. Indeed the remaining paths start
in one sector at \(a\) and lie in a single complementary
face. The two strands at the boxes are now parallel. Opposite signs still give opposite
braid exponents. Sliding by a half turn and cancelling deletes
the two names. Rotation preserves every other signed box and
the order of visits along each oriented path.

## When one functional is zero

Use \(v,l,l',p,q\) as in the
[coefficient proof](jones-braid-defect-one.md#the-one-surviving-cycle).
Name the two fixed occurrences \(a,b\), of covectors \(l,l'\).
Write \(i,j\) for the two moving covectors as well as for chosen
representatives. We have
\[
                Jv=p+q=i+j,\qquad
                A_{i,e}+A_{j,e}=\lambda_e(v).
\]
The first identity is the definition of \(\Omega\), since
only \(l,l'\) evaluate to one on \(v\). The second follows
from the [co-core pairing](jones-seifert-flow.md#reading-the-data-directly-from-the-knot).
Thus the rows of \(i,j\) differ exactly at \(a,b\).

* If \(p=0\), the two fixed rows agree, and their total
  writhe is zero. Redistribute it as \(1,-1\) and erase.
* If \(q=0\), we have \(l+l'=Jv\), so the rows of \(a,b\)
  differ exactly at \(a,b\). Their signs are \(1,-1\) in
  some order by the unit absolute writhe in the coefficient proof.
  The parallel variant erases them.

The rows of \(i,j\) now agree, proving transfer. In particular
this argument works for a pair in a whole moving bundle.

## The mixed case

The possibility left is \(p=i,\ q=j\). The exceptional
generator, denoted by \(A_1\) here, occurs exactly three
times, as the opposite singleton crossings \(a,b\) and the
moving box \(i\). Indeed its moving columns are independent
and their sum is \(p\). We first locate \(j\).

On either of the Seifert circles for \(A_1\), draw the disk
arc connecting the feet of bands \(a,b\) in a representative
of \(v\). For any other generator bundle, represent a cycle
by pairing its selected band ends on its two disks. The
intersection with \(v\) in the untwisted surface counts the
selected ends between \(a\) and \(b\) on a shared disk, modulo
two. This follows by the alternating-end test in that disk.
Only neighboring generators share a disk with the exceptional
bundle. Hence on each neighbor, \(q\) sums the coordinates
of occurrences in one of the cyclic intervals between \(a,b\).
The complementary interval gives the same functional on even
subsets.

It follows that \(j\) belongs to one neighbor, say \(B_1\),
and **one interval contains just the occurrence \(j\) of
that neighbor**. Indeed two subsets of a bundle give the
same functional on even subsets only when equal or complementary.
For a bundle of size two choose the representative there
and transfer any desired weight to it. Call this interval
\(I\), interchanging the names of \(a,b\) so it runs from
\(a\) to \(b\). The other neighbor, if present, has all its
occurrences on just one side of \(a,b\). Call it \(C_1\).
By reflecting strand positions if needed, take the three
indices in the order \(C_1,A_1,B_1\).

### No occurrence of the other neighbor inside the interval

If \(i\) also occurs in \(I\), its box is adjacent to \(a\)
or \(b\) after commuting distant indices. Move it outside
\(I\) across that crossing. A crossing commutes with an odd
antiparallel box at the same braid index. Indeed the crossing
slide rotates the box through a half turn about its vertical
axis, and the horizontal string of crossings is unchanged.
We may therefore suppose \(I\) contains no \(i\).

Slide \(a,b\) next to \(j\) using distant commutations.
The diagram has the local relation
\[
        A_1^\epsilon T_{B_1} A_1^{-\epsilon}
             =B_1^{-\epsilon} T_{A_1} B_1^\epsilon ,
\]
where \(T\) is the box at \(j\). To see it, the outside
strand passes under both strands going into and out of
the box, or over both, and can be drawn on the other side
of the box. This is the tangle version of Reidemeister III.
There are now just two boxes on \(A_1\), namely \(i\) and the
transported \(j\). Their base rows agree by the two-crossing
bundle relation. Thus the twist changes transfer.

### All occurrences of the other neighbor inside the interval

If \(i\) lies outside \(I\), the part on the \(C_1\) side
is attached along just the one arc from \(a\) to \(b\) on
that side. More explicitly the half of the annular diagram
through the left position of \(A_1\) can be cut off along
the gap to \(C_1\), detouring around all the \(C_1\) boxes
and the segment of that position between \(a,b\). The cuts
meet just the ends of that segment since all \(C_1\) boxes
are there and \(i\) is outside. All strands farther to the
left close in this subdiagram. There is only one arc and
no closed component by knothood. This gives a connected
summand, common to all redistributions at \(i,j\).
Straighten its arc, apply the preceding case to the remaining
diagram and take the connected sum again.

Finally suppose \(i\) lies inside \(I\). On the shared
Seifert circle for \(A_1,B_1\), the only interruptions in
\(I\) are the boxes \(i,j\). Their consecutive ends are
joined by a short arc with no crossing. Their other two ends
on this same circle are joined as follows:

* Follow the two outer portions of \(I\) to \(a,b\).
* At those two crossings the strands continue across to
  the \(C_1\) side of \(A_1\), where the **complementary**
  interval has no interruption at all.

Thus the second joining arc crosses the rest of the diagram
only at \(a,b\). It goes over at both or under at both,
because these crossings have opposite signs and the arc
changes sides. The short and long joining arcs, closed by
short transverse arcs at the two boxes, form a simple
projected circle. They bound an embedded disk missing all
other strands: raise its interior above the whole diagram
in the over case, or lower it in the under case, with a
narrow collar following the boundary. This works whichever
of \(i,j\) comes first. Thicken the disk viewed as a rectangle
whose two long sides are the joining strands. The twisting
circles at its two short sides are parallel in this product
neighborhood. The two joining strands have opposite orientations,
since each site uses the incoming and outgoing ends on a
single Seifert circle. A full twist transfers from one end
to the other. This proves the last case.

The conclusion removes two *rates*. The fixed diagram and
the remaining variables can still describe a nontrivial knot.
In particular no detection statement for isolated Jones-one
points is used or proved by this slide.

## Small examples

The [one missing dimension example](jones-braid-defect-one.md#checks)
has \(p=0\). The commands below illustrate \(q=0\), the mixed
case with a Reidemeister III slide, and the final mixed case
with the long joining arc, in that order.

~~~sh
python3 -S scripts/jones-circle-line.py 3 1 -1 1 2 -1 2 --rates 1 -1 1 0 0
python3 -S scripts/jones-circle-line.py 3 1 2 -1 -1 2 2 --rates 0 1 -1 0 1 0
python3 -S scripts/jones-circle-line.py 4 2 1 3 2 1 -2 3 --rates 1 -1 0 0 1
~~~

In the last example the fixed crossings are numbers 1 and 6.
The interval between them contains both occurrences of
generator 1, just the first occurrence of generator 3 and
the moving box on generator 2. The checker merges the two
labels 2 and 3. The label 12 still varies and the resulting
Jones polynomial is nonconstant. The first two examples
have Jones one throughout. The checker verifies only the
polynomial consequences of the slides.
