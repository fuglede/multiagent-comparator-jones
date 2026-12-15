# Adding a triangle along an edge of a 2-tree

This finishes the [partial 2-tree theorem](jones-partial-two-trees.md).
We work in the lower rank case after the reductions in
that note. The connected graph has rank \(t\), the
number of triangles, and every block is a 2-tree. Write
\(V(e^h)=1+\sum_{j\ge2} c_j h^j\), with \(c_2=c_3=0\).
Use \(r_i=x_i-1\), calling values one and zero marked
and unmarked. There is at most one exceptional value,
\(-1\) or 2. Put
\[
             \mathcal D=c_5-6c_4,\qquad
             \mathcal E=c_5-\tfrac{19}3 c_4 .
\]

The main point of the proof is a local estimate when a
triangle is added to a block along an edge. Accounting
for a square at each vertex makes all the other changes
linear in the values of the incident blocks. We then
get a strictly negative bound for \(\mathcal D\) in
the cases of \(r_o=-1\), overlapping attachments and
the seven-vertex component. In the remaining case
\(r_o=2\), we prove
\[
             \mathcal E\le 8t-82-26f,                            \tag{1}
\]
where \(f\) counts triangles beyond the first in each
block having triangles. We also prove
\(\mathcal E\le-66\) if the determinant is one.
These imply Jones detection and the sharp threshold
of fourteen triangles for the first five coefficients.

## Local contributions

For a block \(Q\) incident with \(i\) put
\[
 h_i(Q)=\#\{\text{triangles of }Q\text{ at }i\}
                              -\sum_{j:\,ij\in Q} r_j .
\]
In a 2-tree the number of triangles through a vertex
is its degree there minus one, by induction. A bridge
is included in this convention. Away from the root
this gives \(h_i(Q)\ge-1\) unless a neighbor has
value two, when \(h_i(Q)\ge-2\).

In either coefficient bound, put all terms within
a block into its local contribution and add
\(12\sum_{i\in Q}h_i(Q)^2\) there. Then subtract
\[
                      12\sum_i\left(\sum_Q h_i(Q)\right)^2       \tag{2}
\]
globally. Indeed the cross terms at \(i\) give
\(-24h_i(Q)h_i(Q')\), accounting for two triangles
meeting at a vertex, an edge from a triangle to a
mark and two-edge paths between the blocks. No other
connected term through degree five crosses two blocks.
Keep the [scalar change for \(r_o=2\)](jones-triangle-tree.md#rooting-at-three-and-changing-the-coefficient)
separate. It is \(-30\) in \(\mathcal D\) and \(-26\)
in \(\mathcal E\).

Here are the local bounds including the added squares.
Use \(i,j,k\) as **values** at the vertices under
consideration and \(w=i+j+k\). Sum over the three
pairs of positions of \(i,j,k\), including repeats.
For an edge and a triangle respectively define
\[
\begin{split}
 P(i,j)&=-12ij(i+j-1),\\
 E_D(i,j)&=P(i,j)+12(i^2+j^2),\\
 T_D(i,j,k)&=-66+12w^2+12w\\
   &\quad+\sum_{u,v}\big(P(u,v)-24uv+12(1-u-v)^2\big),\\
 E_E(i,j)&=E_D(i,j)+4ij,\\
 T_E(i,j,k)&=T_D(i,j,k)+2-4w+4(ij+ik+jk).
\end{split}                                                       \tag{3}
\]
These are the [single block bounds](jones-triangle-tree.md#rooting-at-the-zero-of-x)
and the [change of coefficient](jones-triangle-tree.md#rooting-at-three-and-changing-the-coefficient)
at effective triangle length \(b=1\). They bound
the same expressions for all larger allowed lengths
by the [length estimates](jones-overlapping-pairs.md#the-bound-at-the-new-vertex),
since \(w\le4\). The length corrections on individual
edges are nonpositive and can be set aside. A length
\(b=-1\) can occur only in the signed overlap case,
where we add \(54-12w\) to \(T_D\).

Use one copy of \(T\) per triangle, one copy of \(E\)
per bridge and **subtract** \(m_e-1\) copies of the
edge term \(E\) on each edge in \(m_e\ge2\) triangles.
For each pair of triangles sharing an edge add
\[
       -84-9(b_1+b_2)+12W\quad\text{in }\mathcal D,\qquad
       -86-9(b_1+b_2)+12W\quad\text{in }\mathcal E,                \tag{4}
\]
where \(W\) sums the four vertex values. To see the
rule, expand (2). After removing the global square,
the terms at a vertex from the triangle interactions
and paths are 12 times the number of incident
triangles plus \(12\sum_{j\sim i}r_j^2\), with the
usual subtraction of 48 per marked corner counted
with weight \(r_j\). This is
[the interaction formula](jones-many-triangles.md#bounding-the-interactions)
with \(r_j^2\) for the diagonal term of a path.
The one-edge terms and \(12\sum r_j^2\) require the
subtraction on duplicate edges. Expanding the square
also counted a shared-edge pair twice as if it met at
one vertex, so add 48 to the
[diamond correction](jones-partial-two-trees.md#terms-through-degree-five).
This gives precisely (4). The
[five-vertex terms](jones-partial-two-trees.md#two-connected-selections-on-five-vertices)
can be dropped in an upper bound since the graph is
chordal.

### Growing a block

Root the incidence tree at a vertex \(o\). Within
each block begin at any triangle containing the parent
vertex of the block. The entire block can be grown by
adding triangles along existing edges. Indeed in a
2-tree with more than three vertices there are two
nonadjacent degree-two vertices, by induction on its
construction. At least one lies outside the specified
triangle. Removing it leaves a 2-tree, as follows also
from the [graph facts](jones-partial-two-trees.md#graph-facts)
by preserving 2-connectivity and the rank equality.
Reverse these removals.

An addition along \(ij\) with new vertex of value \(k\)
increases the two old \(h\)'s by \(1-k\), and gives
\(h=1-i-j\) at the new vertex. The local change before
(2) is bounded by \(T(i,j,k)-E(i,j)\) and (4) for a
single previous triangle on \(ij\). All further terms
of (4) are nonpositive, including for two lengths
\(-1\) since then \(W\le4\). These are estimates
on the final coefficients. All lengths are taken
in the final graph throughout.

## The D bound

For a nonroot vertex of value \(r\) let \(h\) be
the value of its parent block there, and let \(s_j\)
be the values of its child blocks. Allocate the
following terms to the blocks in bounding (2):
\[
\begin{array}{c|cc}
     &\text{parent block}&\text{each child block}\\ \hline
 r=0 & -12|h| & 12|s_j|\\
 r=1 & -3h    & -3s_j .
\end{array}                                                       \tag{5}
\]
This holds by \(|h|\le \sum |s_j|+(h+\sum s_j)^2\)
and \(12z^2\ge3z\) for integers. Denote the amount
subtracted in the first column by
\(g_0(h)=12|h|,\ g_1(h)=3h\). Also subtract 24 from
the parent block of each mark, adding it back at
the end.

An ordinary block, with parent different from the
exceptional vertex, receives the second column at its
parent vertex and the first at its children. The
[ordinary bridge and triangle bounds](jones-triangle-tree.md#distributing-the-interaction-at-a-vertex)
are zero and \(-33\) respectively. For every extra
triangle with ordinary values \(i,j,k\), set
\[
 A_D=T_D(i,j,k)-E_D(i,j)-24k-g_k(1-i-j)+24(1-k).
\]
Here \(24(1-k)\) bounds changes at the two old
endpoints by (5). For positive lengths the total
change is at most
\[
                    A_D-102+12(i+j+k+1)\le-72.                 \tag{6}
\]
The bound follows by substituting \(i+j=0,1,2\)
and \(k=0,1\) in (3). Thus we may still use \(-33\)
per triangle of every ordinary block.

### Root at the value minus one

For \(r_o=-1\) keep the term at \(o\) in (2) to
the end. Use (6) also for additions to a root block
away from \(o\), since the fourth value is still at
most one. For an addition on an edge from \(o\)
take \(i=-1\). There is no charge for the endpoint
\(o\) and again substitution gives
\[
             A_D-12(1-k)-102+12(j+k)\le-72.
\]
Let \(A,N,B\) count first triangles at \(o\) with
zero, one or two child marks, and \(M\) count root
bridges to marks. The first triangles give the
[previous bounds at this root](jones-triangle-tree.md#at-the-root)
with the \(12h_o^2\) terms included. To be explicit,
they give \(-54,-36,-72\), respectively, with an
extra 24 allowed at each child of an \(A\) triangle
having a negative-value child block of its own.
The listed \(-54\) uses the following saving in (5).
Such an unmarked vertex starts with \(h=2\) and
its value only increases. Without a negative child
value, (2) there is at most \(-12h^2\), saving at
least 24 over (5). This saving persists through all
additions. A root bridge gives \(-15\) for a mark
or zero otherwise.

If \(U\) counts the extra allowances, \(U\le 2A\)
and \(U\le t\). Each negative child block needs a
marked child in that block, since its triangle count
at the parent equals degree minus one. The blocks
are distinct. Put \(\delta=A-B-M\). The root sum
of \(h\)'s is \(\delta+s\) for some \(s\ge0\), since
each addition increments it by zero or one.
Restoring \(24t\) and using \(-33\) per remaining
triangle gives
\[
\begin{split}
 \mathcal D
  &\le -9t-21A-3N-39B-15M+24U-12(\delta+s)^2\\
  &\le 9\delta-3N-30B-6M-12(\delta+s)^2 .
\end{split}
\]
For \(\delta>0\) the last square gives strict
negativity. For \(\delta\le0\) equality requires
\(\delta=N=B=M=0\), so \(A=U=0\) and the first line
is strictly negative. This settles \(r_o=-1\).

### The seven crossings at one vertex

Here all \(r\)'s are ordinary and there are \(t-4\)
marks. Root at the attachment vertex. The
[seven-vertex correction](jones-pair-twins.md#finishing-the-estimate)
is \(-78-72r_o+48S\), where \(S\) is the sum of
child block values at \(o\). In (2) use
\(48S-12S^2\le -3S+55\). Thus (5) with an extra
55 still applies at \(o\) for either value.
If \(o\) is marked its 24 has no parent block
and need not be restored. Consequently
\(\mathcal D\le -78-72r_o+55-33t+24(t-4)<0\).

### An overlap

Here \(r_o=2\) comes from an
[overlap of attachments](jones-overlapping-pairs.md#the-reduced-graph).
The scalar and restoration of marks give
\(-30+24(t-3)\). If \(o\) meets only bridges there
are at most three. Using the individual negative
squares at the root instead of their sum squared
gives an upper bound since the \(h_o\)'s are
nonpositive. For a marked end the path gives \(-48\) and the
two added squares give 60, from which we subtract
\(12+24-6\). For an unmarked end the path gives
zero and the added squares give 48, from which
we subtract 24. Thus allow 24 for each root bridge,
giving at most \(-30+24(t-3)-33t+72<0\).

Otherwise \(o\) lies on exactly one triangle, with
other values \(i,j\). There may be one further
bridge to a mark. It gives \(-18\) and an interaction
at most 24, hence at most six altogether. The first
triangle including the root square gives
\[
 T_D(2,i,j)-12(1-i-j)^2-g_i(-1-j)-g_j(-1-i)-24(i+j)
                                                        \le6 .
\]
Further additions in this block are away from \(o\).
For a new triangle with \(b\ge1\) use the ordinary
estimate with one change. The previous triangle may
have \(b=-1\) or may include \(o\), so use
\(A_D-84+12(i+j+k+2)\le-24\) for the addition on
any edge of values \(i,j\). A new triangle with
\(b=-1\) must use the edge opposite \(o\). Use
the first triangle, of length one, in (4). Both old
endpoints are children of the block, so (5) bounds
the change there by \((24-15(i+j))(1-k)\). Including
the length correction for the new triangle gives
\[
 A_D-15(i+j)(1-k)+54-12(i+j+k)
                           -84+12(i+j+k+2)\le-24 .
\]
Again these are the six substitutions in (3).
Thus \(\mathcal D\le-30+24(t-3)+6+6-24(t-1)<0\).
This also treats several negative effective lengths
on the same subtracted edge.

## The E bound at an arbitrary value two

It remains to consider \(r_o=2\) without the overlap.
All lengths \(b\) are positive. As in the
[determinant proof](jones-triangle-determinant.md#distributing-the-fifth-coefficient),
subtract 24 at every block per marked child, restore
\(24(t-3)\), and allot 24 to each triangle. Together
with the scalar this leaves \(-98\) globally.
At \(o\) give each block \(-28h_o\), leaving
\(28\delta-12\delta^2\le16\) for \(\delta=\sum h_o\).

Use \(a=\sum_j(s_j)_+\), \(b=\sum_j(-s_j)_+\) at
a nonroot vertex, with \(s_j\) its child values and
\(h\) its parent value there. For each child block
use the indicated contribution to the last column.
Here \(b\) counts negative values with magnitude,
independently of triangle lengths.

| Vertex | Subtract from parent block | Add to child blocks |
|---|---:|---:|
| Unmarked | \(12|h|\) if \(h\ge-1\), 48 if \(h=-2\) | \(36a+12b\) |
| Marked | \(3h\) if \(h\ge-1\), 28 if \(h=-2\) | \(16a+3b\) |

Indeed let \(\lambda\) equal the last column minus
the middle column plus \(12(h+a-b)^2\). It is
nonnegative by (5) for \(h\ge-1\), and at \(h=-2\)
by the [same two inequalities as for a tree of triangles](jones-triangle-tree.md#rooting-at-three-and-changing-the-coefficient).
It is the exact excess of our charges over (2).
For the estimates at a root block only, use the
relaxed subtraction
\[
 G_r(h)=
   \begin{cases}
       g_r(h)&h\ge-1,\\
       36-8r&h=-2 .
   \end{cases}                                                    \tag{7}
\]
The twelve units retained for an unmarked vertex
with \(h=-2\) will also cover its possible positive
descendant term below. For blocks not meeting \(o\)
we always have \(G_r(h)=g_r(h)\).

### Block estimates

An ordinary block with one triangle has bound at
most eight by the [single block table](jones-triangle-determinant.md#distributing-the-fifth-coefficient).
An ordinary bridge gives at most zero. For additions
put
\[
 A_E=T_E(i,j,k)-E_E(i,j)+24-24k-G_k(1-i-j).
\]
In an ordinary block both endpoint changes together
cost at most \(48(1-k)\). At the parent the charge
can increase by at most 36, and at a child by at
most 12. Thus each additional triangle gives at most
\[
               A_E+48(1-k)-104+12(i+j+k+1)\le -44 .             \tag{8}
\]

In a root block with at least two triangles use
(7) on all its children. The first triangle gives
\[
 T_E(2,j,k)+24-24(j+k)-28(1-j-k)
                              -G_j(-1-k)-G_k(-1-j)\le8 .
\]
For \(h\ge-2\), \(G_r(h)-G_r(h+1)\le24+7r\).
Thus the next triangle, whether on an edge away
from \(o\) or one with \(i=2\), gives respectively
\[
\begin{split}
  A_E+(48+7(i+j))(1-k)-104+12(i+j+k+2)&\le-18,\\
  A_E+(-4+7j)(1-k)-104+12(3+j+k)&\le-18 .
\end{split}                                                       \tag{9}
\]
The second line uses \(-28(1-k)\) at \(o\). The
bounds (8) and (9) follow from (3) at the same
two possible new vertex values and three old sums
(or just two choices of \(j\) in the second line).
For a root block with one triangle or a bridge use
the original subtraction in the table, giving at
most eight or zero.

For every block we have at most eight for the first
triangle and at most \(-18\) per additional triangle.
This proves (1).

### The coefficient threshold

When all triangles are edge-disjoint the
[sharp bound](jones-triangle-tree.md#a-congruence-and-the-sharp-threshold)
already applies. Otherwise \(f\ge1\), so if
\(t\le14\) and \(c_4=c_5=0\), (1) requires
\(t=14,\ f=1\), with at most four units to spare.
There is just one diamond. Any length \(a_e\ge3\)
loses at least eight, and any \(b\ge3\) loses at
least eight even before the edge terms. Indeed the
latter loss is at least
\(4(b-1)+9(b^2-1)/4-3b^2/2>8\) for \(b\ge3\).
Hence all edges and triangles are short. The fourth
coefficient is
\[
                    c_4\equiv -12-6t+6\pmod{12},
\]
using the scalar, the triangles and (3) of the
[shared-edge calculation](jones-partial-two-trees.md#terms-through-degree-five).
This is nonzero at \(t=14\). Together with the upper
rank and \(\mathcal D\) bounds this proves the corollary.

## The determinant cut for larger blocks

Assume \(|V(-1)|=1\). The
[divisibility rules at a cut vertex](jones-triangle-determinant.md#cutting-at-a-vertex)
still hold, including for a branch containing a large
2-tree. Indeed its color sum with the boundary
color fixed is constant on nonzero boundary colors.
Change basis on one side of the bipartition and use
the inverse transpose on the other. The integrality
proof via zero tests at the cut works on this entire
group of sites. Thus the restrictions on small
branches hold with an arbitrary exterior.

Recall that a descendant tree is plain if all
descendants are unmarked and all blocks below are
short bridges. Let \(A_j\) be a short triangle branch
with both children unmarked and just \(j\) of those
children carrying an additional short bridge to a mark,
with all other descendants plain. Let \(U_1\) be a short
bridge to an unmarked vertex carrying \(A_1\) with
otherwise plain descendants. By the
[small calculations at a cut](jones-triangle-determinant.md#four-small-calculations-at-the-cut),
\(A_0,A_2\) are impossible anywhere. At a single vertex
there is at most one \(A_1\) and at most one \(U_1\).

Use the charges above, with the original middle column
and the exact subtraction of \(\lambda\). Let \(T_i\)
be the bound for all blocks below a nonroot vertex \(i\)
minus all the vertex excesses in that subtree, including
\(\lambda_i\). We explain the extension of the
[branch induction](jones-triangle-determinant.md#the-branch-bound)
in detail so that its hypotheses on block sizes and
vertex values can be checked.

For an ordinary block of \(s\ge2\) triangles, (8)
bounds its contribution before descendants by
\[
             8-44(s-1)\le -36,\qquad
             8-44(s-1)\le -16h_i(Q)
\]
since \(h_i(Q)\le s\). This handles **all** its
possible values. A value zero now has one more
possible source, costing at least 36. A value \(-1\)
also has this alternative. A value greater than one
is possible only for these larger blocks.

Induct from leaves. Children below \(i\) have incoming
values at least \(-1\), since the exceptional vertex
is the root. The following bounds close the induction.

* For \(h\ge-1\), \(T_i\le0\). At an unmarked
  vertex with descendants not plain the bounds
  improve to \(-24,-16\) at \(h=0,-1\), respectively.
  At a marked vertex use \(-15\) at \(h=-1\)
  and \(-8\) at \(h=0\) with descendants not plain.
* At \(h=1\) an unmarked vertex with \(T_i>-8\)
  has plain descendants except possibly for one
  short bridge to a mark with plain descendants.
* For \(h=-2\), a marked vertex has \(T_i\le-16\).
  An unmarked vertex has \(T_i\le8\), and if positive
  supports just \(A_1\) with otherwise plain descendants.

For an unmarked vertex use \(T_i\le8a-\lambda_i\).
At \(h\ge2\),
\[
 \lambda_i-8a=28a+12b-12h+12(h+a-b)^2\ge0
\]
by \(z^2\ge z\) for integral \(z=h+a-b\).
At \(-2\le h\le1\) the expression is exactly
\[
                 28a+12b-12h^2+12(h+a-b)^2 .
\]
At \(h=0,-1\) this gives the stronger bounds for
\(a+b>0\). A zero-value branch either costs at least
24 or is plain, by induction on its child if it is
a bridge, and by the block bounds otherwise. At \(h=1\)
the displayed expression is at least eight except for
\((a,b)=(0,0),(0,1)\). A negative branch costing
less than eight must be the stated bridge to a mark,
by the single-block bounds, the loss on long edges
and induction. At \(h=-2\) the only negative value
of the expression is \(-8\) at \((1,0)\). For \(T_i>0\)
the positive branch must then be a short single
triangle and both children must have \(T_j>-8\)
at \(h=1\). This gives \(A_0,A_1,A_2\), of which
only \(A_1\) is allowed.

At a marked vertex the positive branches contribute
at most \(-16a\). This holds for large blocks by (8).
For a single triangle of positive value both children
are unmarked with \(h=0\). Either there is a loss of
at least 24 by induction or a loss of at least 26
on a long triangle, since otherwise the branch is
\(A_0\). The [26-unit loss](jones-triangle-tree.md#a-congruence-and-the-sharp-threshold)
can use all the edges of a single triangle block, as
these are unshared. Thus \(T_i\le-16a-\lambda_i\).
If \(a=0\), at \(h=-2,-1\) the excess is at least
20 and 15 respectively. At \(h=0\), \(b>0\) gives
at least 15 and the zero-value branches are plain
or cost at least eight, using induction at \(h=-1\)
on the child of a bridge. This proves the claims.

A root block with \(s\ge2\) triangles and all its
descendants contributes at most \(8-18(s-1)\le-10\).
Indeed the only children with a possible positive
\(T_i\) are unmarked at \(h=-2\), and the reserved
twelve units in (7) cover their eight. This argument
applies at every child separately.

For the other root blocks the
[original finishing argument](jones-triangle-determinant.md#finishing-at-the-root)
now applies. A single triangle with marks or a bridge
to a mark contributes nonpositively by the \(h=-2\)
estimates. With unmarked children the only possible
positive branches are \(A_1,U_1\), each contributing
at most eight. We obtain
\[
                   \mathcal E\le-98+16+16=-66 .
\]
This completes the proof.

## Summing the full polynomial

For an independent check, the
[elimination algorithm](../scripts/jones-two-trees.py)
sums the entire polynomial for **any partial 2-tree
with clique labels**, allowing signed lengths and
arbitrary \(x_i\) subject to the binary bipartition.
More precisely, include singleton powers in the site
exponents. A pair or triple label has an integral
multiplicity and its vertices lie on the same side.
On an edge covered by labels their total multiplicity
is odd. The ends of every uncovered edge lie on opposite
sides. A negative pair multiplicity can therefore be
used to correct double counting by two triples.
There is no derivative or rank assumption for this
algorithm. Use the [site weights](jones-sparse-cycles.md#summing-out-one-coordinate-per-pair)
with \(X=-t_{\rm Jones}\), \(q=2-X-X^{-1}\). At a
vertex of degree \(d\) with signed outside incidence
\(l\), the weights at zero and active colors are
\[
                       H,\quad C X^{2x-2d-l}.
\]
Each pair or triple label contributes \(X\) to its
signed power on a nonzero color sum. Each uncovered
edge contributes \((-1)^{u\cdot v}\).

Eliminate vertices in the width-two order of the
[graph test](jones-partial-two-trees.md#graph-facts).
Start a fill edge at weight one. When eliminating a
site, include its present site and incident edge
weights, as well as each triple label whose first
vertex is being eliminated. The result multiplies
a site, an edge or the final scalar.

Only **five entries per edge** are needed. Separate
the cases of two zero colors and just the first or
second zero. For two active colors on the same side
separate equal and distinct. On opposite sides
separate orthogonal and nonorthogonal. These are
the orbits under the simultaneous changes of basis
above for binary dimension at least three. In
particular no choice of basis at a fill edge matters.

For fixed boundary colors and any prescribed combination
of input classes and triple test, the count of allowed
eliminated colors is affine in \(q\). Indeed the
constraints are equalities to specified vectors
(zero, a boundary color or their sum), or specified
dot products with at most two vectors, or complements
of these tests. After inclusion and exclusion an
intersection contributes zero, one or \(q/2^j\)
for \(j=0,1,2\). The relations determining the case
are fixed by the boundary orbit. Thus the two tables
at \(q=8,16\) determine the exact affine polynomials.
This only tabulates local multiplicities. Evaluating
the polynomial itself at two points would not suffice.
The identity for formal \(X\) follows as usual by
using all binary dimensions. Clearing one \(X-1\)
at each site leaves Laurent polynomial operations
since \((X-1)H=X+X^3\), \((X-1)C=X+X^2\).
Divide out the common factors at the end.

### A family with one edge in every triangle

Use \(t\ge2\) here for the number of triangles.
Begin with the word
\[
  0,\ 2,3,\ldots,t+1,\ z,\ 1,\ 0,\ z,\
                    t+1,\ldots,3,2,\ 1 .
\]
Keep \(z\) positive. Use the
[pair replacement](jones-sparse-cycles.md#examples-in-every-order-from-four-on)
on all the numbers. At \(0,1\) take internal bits zero
and negative lengths \(2t+3,2t+1\) respectively.
At all other pairs take bit one and negative length
one. The plane word test holds. In the checkerboard
notation take \(\sigma_0=\sigma_1=0\), and one at
all other pairs, since the one positive length is
on \(01\). The bit on \(z\) is one, the bits at
pair members and their negatives are
\(\sigma_i+\chi_i\) and \(1+\sigma_i\) respectively.
These satisfy the [degree and common neighbor tests](jones-many-triangles.md#examples-needing-degree-five).

This gives \(7t+9\) crossings, with \(r_0=-1,r_1=0\)
and a mark at each of the \(t\) tips. Substitution gives
\[
             V(e^h)=1+3t(t+1)h^4-3t(t+1)(2t+1)h^5+O(h^6).
\]
For example there are \(\binom t2\) diamonds and
\(\binom t3\) five-vertex selections of the two
centers with three tips, each such set contributing
\(-36\) in the table. The
[checker](../scripts/jones-partial-two-trees.py)
also verifies the exact polynomial recursion on this
family, fans with signed lengths, induced holes, and
the fifteen-triangle example. The
[Lean file](../Proofs/JonesPartialTwoTrees.lean)
checks the arithmetic for adding triangles and the
bounds used in the proof. The result is a paper
theorem. The [forest neighborhood argument](jones-forest-neighborhoods.md)
extends detection to further graphs with a \(K_4\) minor.
