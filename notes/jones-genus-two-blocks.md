# Genus two with several cyclic blocks

**Theorem (paper proof).** Suppose a knot has a diagram whose
Seifert surface has genus two and whose Seifert graph has at
least two blocks containing cycles. If its Jones polynomial
is one, the knot is trivial.

A block here is a maximal subgraph without a separating vertex,
with parallel edges allowed. Only blocks of positive cycle rank
count in the hypothesis. The conclusion also applies if such a
diagram is reached by [geometric erasures](jones-seifert-flow.md#simplifying-the-actual-knot).
There is no bound on the number of crossings. We use the
[six-label theorem](jones-six-labels.md) and its triangle slide,
and [arborescent detection](jones-arborescent-curvature.md).

The new case has seven distinct nonzero crossing labels. The
calculation eliminates the signed length of an entire cycle by
taking odd powers of a Laurent polynomial. This leaves two small
coefficient arguments. The [symbolic check](../scripts/jones-genus-two-blocks.py)
uses independent weights throughout.

## A tetrahedron and a cycle

Use the notation of the [Seifert formula](jones-seifert-flow.md).
The binary cycle space has dimension four. Its direct summands
are the cycle spaces of the cyclic blocks. Edge labels on
different summands are distinct. Within a block of cycle rank
\(b\), there is one nonzero label for \(b=1\) and at most
\(3b-3\) for \(b\ge2\), by suppressing degree-two vertices.
For a nontrivial partition of four this gives at most seven.
Equality requires ranks three and one, contributing six and
one labels respectively.

Erase bridges and opposite-sign copies of equal rows. If the
number of distinct nonzero rows falls below seven, apply the
six-label theorem. Otherwise every one of the original seven
classes survives. Their dependencies are unchanged. Indeed
the erasures restrict the interlacement matrix to the remaining
names, and retaining a representative of every nonzero row also
retains a representative of every nonzero column. By the
[co-core pairing](jones-seifert-flow.md#reading-the-data-directly-from-the-knot)
these dependencies are precisely those of the edge covectors.

In particular the cyclic blocks still have the indicated ranks.
To see this directly, a splitting of the covectors into two
sets spanning complementary subspaces splits the binary cycle
space into cycles on the respective edge sets, by duality.
No simple cycle can use both sets. Conversely a block cannot
be split this way, as any two edges in a cyclic block lie on
a common simple cycle. The six distinct covectors of rank
three cannot split further by the same label bound. All
surviving copies of each label now have one sign.

The two blocks meet at a single vertex since no bridges remain.
The rank-three block with its degree-two vertices suppressed
has exactly six edges. It has four cubic vertices and all
six labels are distinct. A two-edge cut would give equal
labels, a loop would force a bridge and a doubled edge
would give a two-edge cut. Thus the original block is a
subdivision of \(K_4\). The rank-one block is a cycle of
even length since the Seifert graph is bipartite.

### The attachment and the projection

Each block by itself gives an ordinary planar ribbon graph
for the **other** smoothing. In fact at a Seifert circle all
other vertices and bands of that block are on one side,
by connectivity after removing the vertex. Take the disk on
the unused side of each circle, ignoring the other block.
These disks have disjoint interiors on the sphere and the
untwisted crossing rectangles join them in the plane.
Consequently the form \(\Omega\) vanishes within each block.
This argument permits a shared circle in the middle of a
subdivided edge.

Write \(z\) for a cycle of the tetrahedral block and \(r\)
for the extra cycle. The only possible pairing is
\(\Omega(z,r)\), given by alternation on the shared disk.
It must be nonzero for some \(z\). Otherwise \(r\) is in
the radical of the knot intersection form \(J\), since the
two blocks use disjoint edges and \(r\) has even length.
Hence the two feet of \(r\) separate the incident legs of
the tetrahedral block into two nonempty groups. There are
only two or three legs. Choose a side with one leg. Then
\[
                        \Omega(z,r)=q(z),
\]
where \(q\) reads that leg's edge. In particular the blocks
occupy opposite sides of the shared circle. If on the same
side, disjoint paths in that side joining the alternating
feet of the two cycles would be impossible.

This description also recovers the actual knot diagram.
On a degree-two circle away from the attachment, the two
arcs between crossing sites bound an empty bigon on the
unused side. Merge along these bigons. The extra cycle
becomes a string with both ends on the shared circle.
Its feet flank the isolated leg, so the two intervening
arcs join that string to the first crossing of the leg.
They are consecutive at each disk and bound an empty
bigon after the string is collapsed to a disk. Equivalently,
take the disk on the cycle side of the shared circle and
extend it across just the flanked crossing. This is a
tangle sum up to rotation. Continue along the path for
\(q\), merging at its other degree-two vertices. At a
shared circle of degree two *within the tetrahedral block*,
the two arcs on the remaining side of the expanded disk
go to the next crossing of that path, allowing this same
sum. Thus we get the medial graph of the tetrahedron,
an octahedron, with one arborescent tangle at \(q\) and
five ordinary twist strings elsewhere. The five strings
all have their oriented smoothings selecting the same
checkerboard color, from the planar disks of that block.

Use the plane **dual** \(P=K_4\) of the suppressed tetrahedron
to express its cycles as cuts. Each edge label now reads the
difference of its endpoint values, modulo two. Adjacency of
distinct edges is preserved by tetrahedral duality. It will
therefore suffice to find **two incident edges of \(P\) away
from \(q\), of signed lengths \(+1,-1\)**. They are genuine
single crossings, by the sign erasures above. The
[triangle slide](jones-six-labels.md#why-only-the-octahedron-needs-a-new-argument)
then gives an arborescent diagram. The slide works even if
the third corner is the tangle at \(q\).

## The two parity patterns

Let \(m_e\ne0\) be the signed length at each edge of \(P\),
and \(h\ne0\) the even signed length of the extra cycle.
Let \(O\) consist of the edges with odd \(m_e\). The restriction
of \(J\) to the cut coordinates of \(P\) is the binary reduced
Laplacian of \(O\), since \(\Omega\) vanishes on this block
and each odd edge adds its covector square. In particular
\(O\) is Eulerian by alternation. This restriction has a
one-dimensional radical, on which \(q\) must be nonzero,
since \(J\) is nondegenerate in dimension four. Hence \(O\)
is either

* a triangle, with radical the cut isolating the fourth
  vertex, so \(q\) is one of the three even spokes, or
* a square, with radical the cut between its two color
  classes, so \(q\) is an odd edge of the square.

Indeed each displayed cut pairs trivially with every cut
on the indicated odd graph. In either case contracting
\(q\) and combining parallel lengths gives a triangle of
three odd weights in the sense of exponent parity.

## Eliminating the extra length

Put \(X=-t,\ Y=X+X^{-1},\ D=2-Y,\ H=X^h,\ x_e=X^{m_e}\)
and \(M=\prod_e x_e\) over the six edges. Let \(F\) be the
state sum on these edges alone with zero form. A set of
present edges \(T\) contributes \(D^{\dim U}\) times its
weight \(\prod_{e\in T}x_e\prod_{e\notin T}(1-x_e)\),
where \(U\) is the space of cuts vanishing on omitted edges.
Write \(F_0\) for \(F\) with \(x_q=0\). Then
\[
                  D^2 V=(1-H)F+DH F_0.                         \tag{1}
\]
Indeed when the extra cycle is omitted the exponent is
\(\dim U\). When present, it is
\(\dim U+1-\operatorname{rank}(q|_U)=1+\dim(U\cap\ker q)\)
by the pairing above. Imposing \(q=0\) on cuts even when
present is the same as forcing the edge omitted, since
its two weights sum to one. This proves (1).

Write \(F=1+(D-1)E\), \(F_0=1+(D-1)E_0\). Then
\[
 E=\sum_{\pi} \prod_{e\in\partial\pi} x_e
       -YM\sum_e x_e^{-1}+Y(Y+1)M,                              \tag{2}
\]
where \(\pi\) runs through the seven unordered two-part
partitions of the four vertices. For a proof regard \(D\)
first as a positive integer. The omitted edges force their
endpoints to have equal colors, so \(D^{\dim U}\) counts
colorings constant on these edges with one vertex color
fixed. Sum first over states. An edge contributes \(x_e\)
between distinct colors and one otherwise. For a partition
into \(k\) color classes the multiplicity is
\((D-1)\cdots(D-k+1)\), giving (2) as a polynomial identity.
For the contraction the three triangle weights \(p,s,w\)
are odd powers and \(E_0=ps+sw+wp-Ypsw\) is even in \(X\).

If \(V=1\), cancel \(D-1\) in (1) to obtain
\[
              (1-H)(E-D-1)+DH(E_0-1)=0.
\]
Multiply by \(2+Y\) and keep the odd powers of \(X\).
Since \(H\) is even and different from one, and
\((2+Y)D=4-Y^2\), this gives
\[
                 \operatorname{odd}((2+Y)E)=Y.                 \tag{3}
\]
All cut products in (2) are even since \(O\) is Eulerian.
Divide (3) by \(YM\). Use **inverse** edge weights below,
denoted by upper-case letters with exponents in lower case
(\(A=X^a\) means \(a=-m_A\)). Each cut product divided by
\(M\) gives the product of inverse weights *internal* to
the two parts. Opposite unit exponents still give crossings
of opposite writhe.

## Odd triangle

Name the triangle edges \(A,B,C\) and their respective
disjoint spokes \(U,V,W\). Equation (3) becomes
\[
 ABC+A(U+VW)+B(V+WU)+C(W+UV)+3Y
     = ABCUVW+2(A+B+C)+Y(U+V+W).                              \tag{4}
\]
Suppose the triangle lacks an opposite unit pair. Invert
\(X\) if necessary so that none of \(a,b,c\) equals \(-1\).
At exponent \(-1\) the right coefficient is at most one
plus the number of \(-2\)'s among \(u,v,w\), since the
even exponents are nonzero. Thus at least two are \(-2\).

If all three are \(-2\), let \(k\) count \(+1\)'s among
\(a,b,c\) and let \(s\) be the total exponent. The matching
spoke products give \(3+k\le3+[s=-1]\) at \(-1\).
But at \(+1\) we need \(3\le2k+[s=1]\), impossible.

If just two are \(-2\), say \(u,v\), equality at \(-1\)
forces total exponent \(-1\) and no additional terms on
the left there. Hence only \(c\) can be \(+1\). Equality
at \(+1\) requires \(c=1\) and \(w=2\). But then
\(a+b+c=1\), so \(ABC\) gives a fourth term at \(+1\)
against only three on the right.

This proves the existence of the opposite unit pair in
the triangle. Neither edge is \(q\).

## Odd square

Name the four edges \(A,B,C,L\) in order, and the diagonals
\(U,V\) so \(ABU,BCV\) are triangles. Write \(d\) for the
exponent of \(L\) and \(s=a+b+c+d+u+v\). Now (3) gives
\[
 \begin{split}
 AC+BL+UV+U(AB+CL)+V(BC+LA)+X^2+X^{-2}+4\\
                   =X^s+Y(A+B+C+L)+2(U+V).                    \tag{5}
 \end{split}
\]
The right constant coefficient equals the number of unit
exponents on the square plus \([s=0]\). At least three are
units.

**Exactly three.** Rotate so \(d\) is the nonunit. Then
\(s=0\) and no summand on the left apart from 4 can
have exponent zero. In particular \(a=c\), and we can
invert to take \(a=c=1\).

* If \(b=1\), then \(u,v\ne-2\) by the terms \(UAB,VBC\).
  Also \(d\ne-3\), since that would give \(u+v=0\).
  There is no term at \(-2\) on the right, a contradiction.
* If \(b=-1\), substitute \(d=-1-u-v\) in (5) and cancel
  common monomials. The remaining multisets of exponents are
  \[
                   \{u+v,-u,-v\}=\{-u-v,u,v\}.
  \]
  A multiset of odd size invariant under negation contains
  zero, impossible since \(u,v,u+v\ne0\).

**Four units.** At most one extra term on the left can be
constant. Thus at most one opposite pair on the square has
unlike signs.

* If the four signs agree, take them positive. At exponent
  \(-2\) the right side must use \(s=-2\), since either
  diagonal equal to \(-2\) in exponent would give two extra
  constants on the left. Hence \(u+v=-6\). At \(+2\) there
  are just three terms on the left and at least four on the
  right.
* For three of one sign, take \(a=b=c=1,\ d=-1\). Then
  \(BL=1\) forces \(s=0\), so \(u+v=-2\). Neither
  diagonal exponent can be \(-2\) because the other would
  be zero. At \(-2\) there are at least two terms on the
  left from \(UV\) and \(X^{-2}\), against just one on
  the right from \(YL\).
* Two adjacent positives and two adjacent negatives give
  two opposite pairs with unlike signs.

Only alternating signs remain. Removing \(q\) from this
square leaves adjacent opposite unit edges. This supplies
the slide and proves the theorem.

## What remains in genus two

After erasures, a genus-two counterexample must therefore
have a single cyclic block and seven to nine distinct labels.
Indeed a drop of rank leaves at most genus one and hence at
most three labels. In the single block the untwisted form
is zero. Its plane dual has five vertices. Delete loops and
merge parallel edges by adding signed lengths, giving a
simple planar graph \(P\). The labels are the endpoint
differences on \(P\), so the edge count is exactly the
number of distinct labels.

The odd edges form either **a pentagon or two triangles
meeting at a vertex**. In fact their reduced binary Laplacian
is now nonsingular, so the odd graph is connected, and it
is Eulerian as before. Its complement in \(K_5\) has all
degrees zero or two. The empty complement is excluded by
planarity. A missing triangle leaves three vertices with
identical adjacency rows and hence a singular reduced form.
A missing square or pentagon gives the two graphs stated.
This reduces the remaining question to two kinds of parity
data with unbounded signed lengths. The [affine calculation](jones-genus-two.md)
and [branched cover certificates](jones-genus-two-cover.md)
finish these cases.

## Reproducing the algebra

~~~sh
python3 -S scripts/jones-genus-two-blocks.py
~~~

The script forms the restricted binary state sum at \(H=0,1\)
for every attachment giving nonsingular \(J\). These values
determine (1) by linearity in \(H\). It checks (2), the
contracted polynomial, and both Laurent differences in
(4) and (5) against the state sum after taking odd powers.
The geometric arguments and the deductions from individual
coefficients are paper proofs.
