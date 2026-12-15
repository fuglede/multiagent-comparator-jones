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
at least **five labels of each sign**.
When both sign blocks are positive semidefinite, the
[lattice argument](jones-independent-lattices.md) extends
detection through genus eight.
The [local coefficient tables](jones-independent-six.md)
give detection through genus six even for indefinite blocks.
When both blocks are Gram matrices of integral vectors, the
[sum of squares argument](jones-independent-squares.md)
excludes determinant one in every genus.
An [integral lift](jones-checkerboard-lift.md) extends the
determinant formula to dependent labels.

The method compares two features of that graph. A Laurent
coefficient near one end sees the labels of just one sign
and a few nearby subsets. The determinant sees the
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

For \(3\le p\) and \(g<2p\), the right side of (3) has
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

**A three-leaf star.** This is the last bipartite graph
on three or four vertices. Call a vertex short if \(m_i=2\).
Use the center as a row and the leaves as columns. Here
\(d=3,\ G_P=w\). For an added row meeting \(j\) leaves,
(5) and leaf deletion give

| \(j\) | \(G\) |
| ---: | --- |
| 0 | \(w^2\) |
| 1 | \(w\) |
| 2 | \(w+w^2-w^3\) |
| 3 | \(w+w^2-w^4\) |

An added column gives \(w\) if attached and \(w^2\) otherwise.
The lowest possible order is \(-2\). Its coefficient counts
short rows meeting all three leaves. If nonzero, it must be
one by (6). Call that row \(y\).

At order \(-1\) the contributions of the original star and
the addition of \(y\) are \(1\) and \(-4\). Removing the
center costs at most one unit of this coefficient. Other
single toggles give zero or positive contributions.
A pair can contribute only for two short additions keeping
rectangular rank one, to reach degree five. In rank one
the non-isolated graph is complete bipartite. If still a
star, the polynomial has degree at most three including
isolates. Otherwise the pair contains \(y\), giving
\(K_{2,3}\) with an isolate or \(K_{2,4}\), each contributing
\(-1\). There are at most \(2g-5\) such pairs. Three or more
toggles cannot contribute. We get a lower bound
\(1-4-1-(2g-5)=1-2g\), contradicting (6).

Thus there is no such \(y\), and the same calculation at
order \(-1\) gives
\[
   1-[\text{center short}]
        +\#\{\text{short rows meeting two leaves}\}\ge0 .
\]
If nonzero this would have to be \(-1\) by (6). So the
center is short and every short outside row meets at most
one leaf.

Now compare **constant terms**. Pair the original star with
the removal of its center. Together they give
\(w-z^2 w^3=2+O(z)\). For each short outside vertex pair
its addition with the simultaneous removal of the center.

* If isolated from \(P\), the pair gives
  \(-z^2 w^2+z^4 w^4\), with constant term zero.
* A column joined to the center gives \(-z^2 w+z^4 w^4\),
  with constant term one.
* A row meeting one leaf gives \(-z^2 w+z^4 w^3\),
  with constant term zero.

A longer addition alone can contribute only for a row of
length four meeting all three leaves, giving \(+1\).
Removing a leaf lowers \(h\) to two, so neither that removal
nor its combination with one more toggle contributes.
Two additions require both vertices short to reach the
constant term. They give a forest with at most three
components or a four-cycle with attached leaves. Indeed
a cycle requires one new vertex of each color, joined to
each other and respectively to a leaf and the center.
Either way the degree is at most three. Three toggles
require three short additions keeping rectangular rank
one. Since no new row can meet all leaves, this gives a
star with at most three isolates, of degree at most four.
Larger sets are excluded by the toggle bound. So the
constant term is at least two, impossible by (6).

This proves the five-label minimum for **each** sign in
any genus.

## Remaining graphs through genus five

We need only treat genus five, with five labels on each
side. A cycle on five vertices of one sign requires color
sizes three and two. Use the smaller color as columns.
Let \(c\ge2\) count common neighbors, \(f\) rows with just
one entry, and \(e\) zero rows. The polynomial is
\(w^e G_{K_{2,c}}\). For the binary rectangular matrix
let \(r\) be its rank, so \(d=e+f+c+2-r\). We have \(r=1\)
if \(f=0\) and \(r=2\) if \(f=1\), the only other option.
Thus (5) has nonzero top coefficient after multiplication
by \(w^e\), since \(e+c+1=d\). This contradicts (4).
So **both signs induce forests**. The same argument applies
to a sign class of size five whenever \(g\le9\), since
\(m(P)\ge10\).

## Definite and singular blocks

Changing basis signs along each tree makes the off-diagonal
entries on its edges all
\(-1\) in the corresponding block \(X\) or \(Y\). Start
with diagonal entries two. Increasing any diagonal preserves
positive definiteness.

Paths have positive definite matrices, with successive
leading minors \(2,3,\ldots\) by the tridiagonal recurrence.
With at most five vertices per sign there is at most one
vertex of degree at least three. A degree-three fork has
arms of lengths \(a,b,c\ge1\) with \(a+b+c\le4\).
Eliminating the three paths leaves
\[
                 2-\frac{a}{a+1}-\frac{b}{b+1}-\frac{c}{c+1}>0 ,
\]
since the largest sum subtracted occurs for \(2,1,1\).
The four-leaf star is positive semidefinite of corank one.
Eliminating the leaves gives \(2-4/2=0\) at the center.
Increasing any star diagonal makes it positive definite.

It remains to consider at least one singular block. A
singular \(X\) here has corank one and rank modulo two
equal to two, by the star description. Thus its adjugate
is divisible by four. In fact every minor of order \(j\ge2\)
is divisible by \(2^{j-2}\), by reducing rows modulo two
and factoring twos from dependent rows. Apply the same
observation to \(Y\) if singular.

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

This finishes the genus-five proof.

## Verification

~~~sh
python3 -S scripts/jones-independent-signs.py
~~~

The [optional cross-check](../scripts/jones-independent-signs.py)
uses subset ranks on small graphs, including extensions of
the star by up to three vertices, and integral determinants.
The proof above does not depend on this calculation. There
is no search over twist lengths.

[Lean](../Proofs/JonesIndependentLabels.lean) checks (5) after
clearing the denominator, some exponent and sign arithmetic,
and the star cancellations. The structural proof
is on paper.
