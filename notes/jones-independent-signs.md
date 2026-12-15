# Jones detection with independent labels through genus five

**Theorem (paper).** Suppose the distinct nonzero
[binary crossing labels](jones-seifert-flow.md) of a knot
diagram are independent and each has nonzero signed total.
If the diagram genus satisfies \(1\le g\le5\), its Jones
polynomial differs from one. The lengths and their signs
are unrestricted.

This extends the [genus-three theorem](jones-independent-labels.md).
In particular a counterexample of diagram genus four needs
at least nine distinct nonzero rows after erasures, and one
of diagram genus five needs at least eleven, if the erasures
leave that genus. At any positive genus we also give a
determinant criterion and prove that Jones one would require
at least **four labels of each sign**. A class of size four
must form a three-leaf star in the graph defined below.
When both sign blocks are positive semidefinite, the
[lattice argument](jones-independent-lattices.md) extends
detection through genus eight.

The method compares two features of that graph. A Laurent
coefficient near one end sees the labels of just one sign
and their one-vertex extensions. The determinant sees the
two induced graphs as diagonal blocks of an integral matrix.
For positive definite blocks the edges between signs can
only increase the absolute determinant.

## Two trees and a signed matrix

Use the notation of the [independent-label formula](jones-independent-labels.md#a-formal-lift-of-the-ordinary-jones-expression).
There are \(2g\) distinct nonzero labels and their signed
totals are \(2n_i\), with \(n_i\ne0\). In label coordinates
\(\Omega=J\) is nondegenerate. Its inverse \(A\) is the
interlacement matrix on representatives. Throughout this
proof the graph used for the sign tests has adjacency
matrix **\(J\)** over \(\mathbb F_2\).

Here is a planar way to see its structure. For the sole
purpose of reading unsigned data one may first change
crossing signs to agree within each class. This changes
neither the signed-word positions nor their interlacements.
Keep the original \(n_i\) for the calculation. Erase zero
rows and [gather each class](jones-six-labels.md#compressing-a-projection)
to a single box. The skeleton has \(2g\) boxes and one
circle in its oriented state. Each box has even length, so
the complementary smoothing of all boxes also gives one
circle, tracing the knot itself.

Use a black checkerboard graph. Let \(B\) be the edges
selected in the oriented state and \(W\) the rest. A subset
\(L\) gives \(2k(L)-v+|L|\) state circles, with \(v\)
vertices and \(k(L)\) components including isolated vertices.
This is the sum of the component count and the cycle rank.
Hence **\(B,W\) are disjoint spanning trees**, each of
size \(g\). With reduced oriented incidence matrices \(M_B,M_W\)
put
\[
                        R=M_B^{-1}M_W .
\]
Every square minor of \(R\) is \(0,1\) or \(-1\). Up to
sign it is the ratio of the reduced incidence determinant
after the corresponding exchange of edges to the original
tree determinant. The determinant is zero off spanning
trees and has absolute value one for trees by removing
leaves.

In the order \(B,W\) we have
\[
                   J=\begin{pmatrix}0&R\\R^t&0\end{pmatrix}
                         \pmod 2 .                             \tag{1}
\]
Indeed switching the smoothing at two boxes of the same
color takes the state from one to three circles. Switching
one of each color gives one circle for a tree exchange and
three otherwise. For this two-label subset the
[state exponent](jones-seifert-flow.md#the-space-and-the-two-forms)
is \((2-1+b)/2\) for the new circle count \(b\), since the
internal oriented circles of omitted boxes cancel the extra
loop denominators. The exponent is also two minus the
corresponding entry of \(J=\Omega\) as an integer bit.
This proves (1).

## The determinant test at any genus

Write \(P,N\) for the positive and negative labels.
Put
\[
          M=2\operatorname{diag}(n_i)+
                     \begin{pmatrix}0&R\\R^t&0\end{pmatrix}.
\]
Then
\[
                        \det M=(-1)^g V_K(-1).                  \tag{2}
\]
Indeed the lift \(F(x,u)\) in the earlier proof gives
\[
       V_K(-1)=F(1,-4)
          =\sum_{S:\ A_{SS}\ \mathrm{invertible}}
                   (-4)^{|S|/2}\prod_{i\in S} n_i .
\]
By complementary nullities the condition is precisely
invertibility of \(J_{S^c S^c}\). In the diagonal expansion
of \(\det M\) the remaining principal minor off the
diagonal entries is zero unless the two colors occur
equally often in \(S^c\). In the equal case it is
\((-1)^{|S^c|/2}\) times a square minor of \(R\) squared.
By (1) and the minor bound this gives (2).

Reorder by signs, writing
\[
                         M=\begin{pmatrix}X&H\\H^t&-Y\end{pmatrix}.
\]
If **both \(X,Y\) are positive definite**, Jones one is
impossible. In fact
\[
              |\det M|=\det X\det(Y+H^t X^{-1}H)
                             \ge\det X\det Y\ge1
\]
with strict inequality for \(H\ne0\). Use integrality and
diagonalize the positive semidefinite correction relative to
\(Y\). If \(H=0\) the sign partition also splits \(A=J^{-1}\).
Then the coefficient of \(u\) in \(F(1,u)\) is
\(\sum_{ij\in E(A)} n_i n_j>0\), since \(A\) is nondegenerate
and all products are positive. Jones one would force this
coefficient to vanish by [the two specializations](jones-independent-labels.md#a-formal-lift-of-the-ordinary-jones-expression).
This last argument also covers an empty sign class.

## The end of the Laurent polynomial

For a set \(T\) write
\[
 h(T)=|T|-\tfrac12\operatorname{rank}_{\mathbb F_2}J_{TT},
 \qquad G_T(D)=\sum_{U\subseteq T}(-1)^{|U|}D^{h(U)} .
\]
Adding a vertex increases \(h\) by zero or one, so
\(\deg G_T\le h(T)\le g\). We can make either sign class
positive by mirroring. Put \(p=|P|,\ d=h(P)\),
\(m_i=2|n_i|,\ m(S)=\sum_{i\in S}m_i\).
Write \(z=(-t)^{-1}\) and \(D=2-z-z^{-1}\).
The [state formula](jones-seifert-flow.md#exact-support)
says that Jones one requires
\[
  \sum_{S}(-1)^{|S|}z^{m(S)}G_{P\triangle S}(D)
                   =(-1)^p z^{m(P)}D^g .                       \tag{3}
\]
Indeed \(G_T\) times \((-1)^{|T|}\) is the coefficient of
the monomial indexed by \(T\). Divide out the positive
monomial including its sign. Each toggle costs at least two
powers of \(z\) and increases \(h\) by at most one.

If \(P\) induces no edges, then \(G_P=(1-D)^p\) and \(d=p\).
The lowest term on the left has order \(-p\), coefficient
one. Equality requires \(m(P)-g=-p\) and the leading sign
on the right to agree. At the next order the right coefficient
is then \(-2g\), while the left coefficient is \(-p-c\),
where \(c\) counts outside vertices of length two with no
neighbor in \(P\). Indeed only those additions achieve
degree \(p+1\) at cost two. This would require all \(2g-p\)
outside vertices to have no neighbors in \(P\), contradicting
invertibility when \(P\ne\varnothing\).
If \(P\) consists of two adjacent vertices then \(G_P=1-D\)
and \(d=1\). Leading orders force \(m(P)=g-1\), hence \(g\)
is odd, while the leading signs require it even.

For \(3\le p\) and \(g\le5\), the right side of (3) has
order at least one, whereas \(1-d<0\). Comparing the two
lowest possible coefficients gives
\[
 \begin{split}
      [D^d]G_P &=0,\\
      [D^{d-1}]G_P
          &=\sum_{i\in N:\ m_i=2}[D^{d+1}]G_{P\cup\{i\}} .
 \end{split}                                                    \tag{4}
\]
The first equality removes the entire degree-\(d\) term.
For the second, a deletion cannot increase \(h\), and two
toggles cost at least two orders net. The signs in (4)
use that \(d-1\) and \(d+1\) have the same parity.

## Delete leaves before taking coefficients

Write \(w=1-D\). Disjoint unions multiply \(G\). Deleting
a leaf preserves \(G\). Indeed in the sum of terms containing
that leaf, toggle its unique neighbor. Adding the neighbor
increases binary adjacency rank by two, since the leaf and
its neighbor give a pivot pair with no change to the matrix
on the other vertices. Thus \(h\) stays the same and the
signs cancel. Consequently a forest with \(k\) components
has \(G=w^k\). We also use
\[
                  G_{K_{2,c}}=w(1+w-w^c),\qquad c\ge1.         \tag{5}
\]
Subsets meeting both colors have rank two. Hence their
sum is \((w^2-1)(w^c-1)/D\), to be added to \(w^2+w^c-1\).

## Three and four labels of one sign in any genus

The right side of (3) need not have positive order in high
genus. Instead use the following rule. If the left side
starts with \(b z^{-j}\), then
\[
           g=m(P)+j,\qquad b=(-1)^{p+j},\qquad
                           [z^{1-j}]\mathrm{LHS}=-2g b.         \tag{6}
\]
This follows from \(D=-z^{-1}(1-z)^2\) and evenness of
\(m(P)\). We already excluded the edgeless graphs.

**A matching with isolated vertices allowed.** For \(k\)
edges we have \(G_P=w^{p-k}\), \(d=p-k\), and \(w=z^{-1}-1+z\).
The leading coefficient is one. By (6), \(k\) must be even.
For \(p=3,4\) this leaves just two disjoint edges on four
vertices. At order \(-1\) the contribution of \(w^2\) is
\(-2\). Only a length-two addition can contribute further,
and by at most one in absolute value. Indeed adding a
vertex gives a forest with at most three components,
since the endpoints of either edge have opposite colors.
Thus the coefficient is at least \(-2-(2g-4)>-2g\).

**A four-cycle.** Here \(G_P=w+w^2-w^3\) starts with
\(-z^{-3}+4z^{-2}\). At the next order the only additional
contributions come from vertices of length two whose addition
preserves rectangular rank one. They give a four-cycle with
an isolated vertex or \(K_{2,3}\), contributing \(+1\) each
by (5). To reach \(2g\) every outside vertex has to do this.
But then the two row vertices of the cycle have identical
neighbors throughout the graph, contradicting (1).

**A four-vertex path.** Now \(d=2,\ G_P=w\). The coefficient
of \(z^{-1}\) starts at one and can only increase. Indeed
an addition gives a forest with at most two components or
a four-cycle with a leaf, which contributes \(+1\) at this
order for length two. This contradicts the negative sign
required by (6).

**A three-vertex path and \(e=0\) or \(1\) isolated vertices.**
Here \(d=2+e,\ G_P=w^{1+e}\). The coefficient at
\(z^{-(1+e)}\) starts at one. Only a length-two addition
creating a four-cycle and leaving all \(e\) isolates can
affect it, adding one. By (6) no such addition occurs.

At the next order \(z^{-e}\) the base contributes \(-(1+e)\).
Removing the middle vertex contributes at worst \(-1\),
and other removals contribute zero. Each length-two addition
contributes at worst \(-1\), since a forest has at most
\(2+e\) components and a new four-cycle with the isolate
attached as a leaf contributes positively. A double addition
could contribute only if both lengths were two and the
rectangular rank stayed one. In rank one the non-isolated
graph is complete bipartite. If it is a star, its degree
in \(G\), including isolates, is at most \(3+e\), below
the required \(4+e\). Otherwise one of the new vertices
already closes the original path to a four-cycle. The
original isolated vertex, if present, must still be isolated
since it misses an original vertex of the opposite color.
This was excluded at the preceding order. Higher numbers
of toggles cannot contribute. The coefficient is therefore
at least
\[
                    -(1+e)-1-(2g-3-e)=1-2g,
\]
contradicting (6).

These are all bipartite graphs on three and four vertices
other than the three-leaf star. This proves the asserted
sign restrictions. In genus four the sizes must be \(4,4\).
In genus five they are \(5,5\) or \(4,6\). In the latter
case the four use color sizes \(3,1\), so the six have
sizes \(4,2\) by (1).

## Remaining graphs through genus five

**Five or six vertices.** A cycle requires two vertices
in the smaller color, now also the maximum. Use them as
columns. Let \(c\ge2\) count common neighbors, \(f\) rows
with just one entry, and \(e\) zero rows. The polynomial
is \(w^e G_{K_{2,c}}\). For the binary rectangular matrix
let \(r\) be its rank, so \(d=e+f+c+2-r\). We have \(r=1\)
if \(f=0\), otherwise \(r=2\). By (5) the first test of
(4) fails unless \(f\ge2\). Thus the only case to check
is six vertices with \(f=c=2,\ e=0\). Here \(d=4\) and
\([D^3]G_P=1\).

In this case deleting any row preserves rank two. The two
common rows are equal and either single row together with
a common row spans. For a one-vertex extension to contribute
at \(D^5\), its rectangular rank must stay two. Deleting any
row still preserves rank, including the new row if one was
added. Thus no term of degree five can omit a row, by
monotonicity of \(h\). The allowable column omissions are
exactly the subsets of columns individually essential for
rank. Indeed each omission has to drop rank by one, and
columns outside the span of all the others are independent
modulo the remaining columns. Summing over those omissions
gives either zero or the sign of the full seven vertices,
\(-1\). This contradicts the second test of (4). Thus **both
signs induce forests**.

## Definite and singular blocks

Changing basis signs along each tree makes the off-diagonal
entries on its edges all
\(-1\) in the corresponding block \(X\) or \(Y\). Start
with diagonal entries two. Increasing any diagonal preserves
positive definiteness.

Paths have positive definite matrices, with successive
leading minors \(2,3,\ldots\) by the tridiagonal recurrence.
There can be at most one vertex of degree at least three
in a connected component. Two would need six vertices
with color sizes \(3,3\) or more than six vertices. A
degree-three fork has arms of lengths \(a,b,c\ge1\)
with \(a+b+c\le5\). Eliminating the three paths leaves
\[
                 2-\frac{a}{a+1}-\frac{b}{b+1}-\frac{c}{c+1}>0 ,
\]
since the largest sum subtracted occurs for \(2,2,1\).
The maximum degree is at most four by the color sizes.
This leaves two exceptions.

* A four-leaf star, possibly with an isolated vertex.
  The star block is positive
  semidefinite of corank one. Eliminating the leaves gives
  \(2-4/2=0\) at the center. Increasing any star diagonal
  makes it positive definite.
* A four-leaf star with an extra vertex on one
  arm. Call the degree-four vertex the center and the
  distance-two vertex the tip. If any of the five vertices
  other than the tip has diagonal at least four, the block
  is positive definite. Indeed set the increased entry to
  four and the rest to two. The determinants for an increase
  at a short leaf, the long arm's inner vertex and the center
  are \(4,12,44\), respectively. The block away from the
  center is positive definite, so the positive determinant
  suffices.

Suppose first both blocks are positive semidefinite, with at
least one singular. A singular block \(X\) here has corank
one and rank modulo two at most two, by the star description.
Thus its adjugate is divisible by four. In fact every minor
of order \(j\ge2\) is divisible by \(2^{j-2}\), by reducing
rows modulo two and factoring twos from dependent rows.
Apply the same observation to \(Y\) if singular.

Multiply \(H,H^t\) by a variable \(s\) in (2). After removing
the overall sign \((-1)^{|N|}\) the resulting determinant is
\(\sum_k T_k s^{2k}\) with nonnegative integral \(T_k\).
Indeed diagonalize \(X,Y\) separately by orthogonal changes
of basis. Each term in \(T_k\) is the square of a \(k\)-row
minor of the transformed \(H\), times all diagonal entries
of \(X,Y\) outside its rows and columns. In the original
integral basis, Laplace expansion expresses \(T_k\) as a
signed sum of products of two \(k\)-row minors of \(H\)
and complementary minors of \(X,Y\) of orders
\(|P|-k,|N|-k\).

Assume \(M\) nonsingular as required by (2). If only \(X\)
is singular, \(T_1>0\) since \(H^t\) cannot kill its kernel.
It is divisible by four by the preceding minor observation.
If both are singular the same argument applies when \(T_1>0\).
Otherwise in diagonal coordinates the entry between the
two zero directions vanishes, but its row and column each
have a nonzero entry. They give a nonzero two-row minor
using both zero directions. Thus \(T_2>0\), and each
complementary minor on the two sides is even since the
singular blocks have size at least five. Again the absolute
determinant exceeds one. This handles all semidefinite cases.

## The exceptional six-vertex tree

There remains only genus five with the small sign class
\(P\) a three-leaf star and the other \(N\) the six-vertex
exception.
Assume the center and all four neighbors in \(N\) have
\(m_i=2\), leaving the tip unrestricted. Use the four
neighbors in \(N\) as rows, with the three short leaves
first. The columns are the center and tip. In \(P\) there
is one row, the center, and three columns, the leaves.

First use (3) at \(P\), where \(d=3,\ G_P=1-D\).
Adding a new row meeting \(j\) leaves of \(P\) gives the
following polynomials by deleting leaves and using (5).

| \(j\) | \(G\) |
| ---: | --- |
| 0 | \(1-2D+D^2\) |
| 1 | \(1-D\) |
| 2 | \(1-2D^2+D^3\) |
| 3 | \(1+D-5D^2+4D^3-D^4\) |

An extra column just adds a leaf or an isolated vertex, so
has degree at most two. The second test of (4) excludes
any new row of length two meeting all three leaves, since
its contribution would be \(-1\) and there is no positive
one.

Next compare order \(-1\). A double addition could contribute
only through degree five. That would require binary matrix
rank one on the six vertices. Its nonzero rows then coincide,
so any added row must be zero because the full three-leaf
pattern is already excluded at length two. This leaves a
star with at most two isolated vertices and degree at most
three. Other double toggles cannot attain degree five.
There is no degree-four term from an allowed single addition
of length two. Removing the center gives \((1-D)^3\) and
removing a leaf gives \(1-D\). Consequently (3) requires
\[
 -1=-[m_{\rm center\ of\ }P=2]
           +\#\{\text{added rows of length two with }j=2\}.
\]
In particular **each of the four rows in \(N\) meets at
most one leaf of \(P\)**.

The first three rows in \(N\) all have internal pattern \((1,0)\).
Their full rows must be distinct by nonsingularity of (1).
It follows that any leaf of \(P\) is adjacent to at most
one of those three rows.

Finally mirror to use (3) at \(N\), where \(d=4\) and
again \(G_N=1-D\). Adding the row of \(P\) with any
pattern toward the center and tip gives degree at most
three. So does adding a column meeting at most one of the
first three rows and possibly the fourth. Indeed each
such addition either gives a forest with at most two
components or creates a unique four-cycle with trees
attached. Removing the tip, the inner vertex of its
arm, or any of the three short leaves gives degree at most
three. Removing the center gives three isolated vertices
and one edge, with polynomial \((1-D)^4\).

Now the term of order \(-2\) comes **only** from removing
the center, and is \(-1\). Indeed the single toggles
just listed have no degree five terms. For two or more
toggles the cost is at least four and the degree at most
\(g=5\). The right side has order at least \(12-5=7\).
This contradiction finishes the proof.

## Verification

~~~sh
python3 -S scripts/jones-independent-signs.py
~~~

The [optional cross-check](../scripts/jones-independent-signs.py)
uses subset ranks on one sign at a time, one-vertex
extensions and small integral determinants. It also checks
the exceptional polynomials. The proof above does not
depend on this calculation. There is no search over twist
lengths.

[Lean](../Proofs/JonesIndependentLabels.lean) checks (5) after
clearing the denominator, some exponent and sign arithmetic,
and the exceptional determinant values. The structural proof
is on paper.
