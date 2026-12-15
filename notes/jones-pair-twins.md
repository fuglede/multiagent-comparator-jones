# Jones detection with edge-disjoint triangles on pairs

**Theorem (paper).** Let \(D\) be a classical knot diagram
in which every negative crossing interlaces exactly two
crossings, both positive. Make a graph \(G\) whose vertices
are the distinct pairs of positive crossings occurring as
such neighborhoods. Join two pairs when their members
interlace. If **no two triangles of \(G\) share an edge**,
then \(V_D=1\) implies the knot is trivial.

There is no bound on the number of crossings, the number
of triangles or the size and attachments of the graph
\(J\) induced on the other positive crossings. The graph
on pairs may be disconnected. The condition on \(G\)
can be tested before erasing opposite-sign twists.
The [partial 2-tree theorem](jones-partial-two-trees.md)
allows triangles to share edges when \(G\) has no
\(K_4\) minor.

The [previous theorem](jones-overlapping-pairs.md) assumed
each component of \(J\) had at most four vertices. Here
we use directed cuts to reduce arbitrary components to
that case and one specific seven-vertex graph. Its entire
effect on the Jones polynomial can be summed at a single
vertex of \(G\).

**Sharp coefficient corollary.** On a connected
interlacement graph under the hypotheses of the theorem
with **one through fourteen triangles** in \(G\), some
coefficient of \(V_D(e^h)-1\) through degree five is
nonzero. At fifteen triangles a
[classical example](jones-triangle-tree.md#fifteen-triangles-suffice-for-cancellation)
first differs at order six.

## Strategy and notation

Work one connected interlacement component at a time,
using [multiplicativity and the unit argument](jones-sparse-negative.md#the-remaining-graphs).
Components with no negatives are covered by positivity.
Components with no triangles in \(G\) are covered by the
[cycle theorem](jones-sparse-cycles.md). We will show
that a component with a triangle has \(V\ne1\).

Write \(V(e^h)=1+\sum_{j\ge2} c_jh^j\) and assume
\(c_2=c_3=0\), equivalently \(v_2=v_3=0\). Use \(H_i\)
for a pair, \(b_i\) for the number of negatives with
that neighborhood, \(\chi_i\) for its internal edge bit
and \(l_i\) for its number of neighbors in \(J\).
The pairs are disjoint, and another crossing sees both
members of a pair or neither, by
[even common neighbor counts](jones-sparse-negative.md#several-negative-classes).
Put
\[
             x_i=(2\deg_G(i)+l_i+\chi_i-b_i)/2 .
\]
Let \(g,\rho,t\) count components, independent cycles and
triangles of \(G\), respectively. We have \(\rho\ge t\)
by edge disjointness.

For each component \(B\) of \(J\) with edges and each
pair \(i\) incident with it, mark \(B\) using one member
of \(H_i\). Put \(+\) at vertices to which it points,
\(-\) at vertices pointing to it, and zero elsewhere.
The direction \(y\to z\) means that the overpass of \(z\)
lies between the overpass and underpass of \(y\) in
cyclic order. Denote the nonzero set by \(T_i(B)\) and
the sum of absolute differences of marks along edges by
\(L_i(B)\), using values \(1,-1,0\).

Put \(d=\sum_B(k_B-1)+N/2-g+1\), where \(k_B\) counts
pairs meeting \(B\), and \(N\) counts nonedges within
the sets of pairs seen by individual vertices of \(J\),
with multiplicity. The [cycle rank identity](jones-positive-comparison.md#a-cycle-rank-obstruction)
reads
\[
 \begin{split}
 4={}&4(\rho-t)+4d+2\sum_i(x_i-1)(x_i-2)\\
     &+\sum_B\big(v_3(B)-8v_2(B)+4\big)
           +\sum_{B,i}(L_i(B)-4).                               \tag{1}
 \end{split}
\]
The last sum uses incidences only. All terms are
nonnegative, since each \(B\) comes from a positive
diagram by smoothing and separation, and
[the links between components](jones-overlapping-pairs.md#there-is-only-one-overlap)
have cycle rank \(d\). In particular if a vertex
of such a \(B\) sees two pairs then \(d\ge1\).

## Promoting twins

Call two vertices twins if their neighborhoods agree
away from the two themselves. They can be adjacent or
nonadjacent. Suppose \(y,z\) are twins in a component
\(B\) of \(J\) with more than four vertices, they see
the same old pairs and their common set of old pairs has
size at most one. They are twins in the full diagram.
We can make them a new pair without changing the Jones
polynomial.

First regroup their ends in the word. Delete \(z\)
and insert it beside \(y\) at both visits, in the same
order for adjacent twins and opposite orders otherwise.
This preserves all interlacements. Then at the first
visit replace \(y\,z\) by
\[
                          s\,s'\,y\,z\,s'\,s .
\]
Take \(s\) negative and \(s'\) positive.

This word is classical. To see it use the
[plane word test](jones-sparse-negative.md#sharpness-and-verification).
The twins have the same checkerboard bit. For adjacent
twins the number of their common neighbors is odd by
even degrees. For nonadjacent twins compare their
bits with the bit of any common neighbor. All old
degrees and common neighbor parities were preserved.
The new vertices have degree two, see both twins and
are nonadjacent. Each other old vertex sees both twins
or neither, and the new bits can both be set equal to
one plus the twin bit plus the internal edge bit.
Thus all parity tests hold. Choose the indicated signs,
keeping the old ones.

In the new diagram the two extra rows cancel by
[equal-row erasure](jones-seifert-flow.md#simplifying-the-actual-knot).
After cancellation the signed interlacement graph agrees
with the original, so the [binary formula](jones-seifert-flow.md#the-formula)
gives the same polynomial. We need only equality of
polynomials, since we are proving nontriviality with
a triangle already present.

The new pair is isolated or a leaf in \(G\), creating
no triangle. Its \(x\) is half the original degree of
\(y\), as the new positive and negative neighbors
cancel in that count. The old \(x\)'s stay fixed.
The new positive \(s'\) is isolated in \(J\).
The total number of outside positives has decreased
by one. Repeat until no such promotion is possible.

## A sharper variation bound

Fix \(B,i\). Let \(P,M\) be the positive and negative
mark sets, \(T=P\cup M\). In \(B\) every vertex has
equal indegree and outdegree. Indeed in the full signed
balance the neighbors in each \(H_j\) cancel, since at
a common neighbor the two directions to the pair are
opposite. Each of \(P,M\) induces an acyclic directed
graph. Reading from the chosen overpass at \(H_i\),
the vertices in each set have identical first-visit
type, so their edges run forward in first-visit order.

Every vertex of \(B\setminus T\) sees equally many
members of \(P\) and \(M\). For such a vertex and
the chosen member of \(H_i\), smooth these two
noninterlacing crossings and take the closed curves
from their disjoint intervals. As in the
[common neighbor argument](jones-positive-comparison.md#plane-words-and-two-counts),
the algebraic intersection of these curves is zero.
All their mutual crossings are positive, since the
outside vertex meets no negatives. Thus at the chosen
member of \(H_i\) the directions to these common
neighbors are evenly divided. The common neighbors
outside \(J\) come in pairs with opposite directions,
giving the assertion in \(B\).

In particular both signs occur. Otherwise \(T=B\)
by connectivity and the last observation, contradicting
acyclicity and balance. The undirected edge cuts of
\(P\) and \(M\) have equal sizes, since the edges
between them contribute to both and the remaining
contributions agree at every unmarked vertex.
Both sizes are even by balance. Hence
\[
          L_i(B)=|\partial P|+|\partial M|=4s,                   \tag{2}
\]
where \(s\ge1\) is the number of edges entering
**each** of \(P,M\).

Each sign set is a union of \(s\) directed paths
from entering to exiting edges. Pair incoming and
outgoing edges at every vertex of the set. Acyclicity
excludes leftover cycles or repeated vertices on a
path. Consequently every vertex in \(T\) has degree
at most \(2s\) in \(B\). We will use two consequences.

* If \(L_i(B)=4\), every vertex of \(T\) has degree two.
* If \(L_i(B)=8\) and \(B\) has minimum degree four,
  each sign set is a singleton. Indeed its first
  vertex in a topological order needs both entering
  edges. A second vertex would have at most one
  incoming edge, since the graph is simple.

## Classifying a remaining large component

Suppose \(|B|>4\) after all possible promotions. Recall
two facts for a connected interlacement graph of a
positive diagram.

* The neighbors of a degree-two vertex are twins by
  even common neighbor counts at nonedges.
* On more than four vertices these neighbors have
  degree at least four. Otherwise they both have degree
  two. If adjacent, this gives a triangle component.
  If nonadjacent, they have a second common neighbor
  which is a twin of the original degree-two vertex,
  giving a square component.

There can be no incidence of \(B\) with \(L_i(B)=4\).
Otherwise take \(w\in T_i(B)\), of degree two by (2),
with neighbors \(y,z\). They are twins in \(B\) of
degree at least four, so neither sees \(i\). A pair
distinguishing them must meet \(w\). Indeed if it
avoids \(w\), the common neighbor parity with \(w\)
at a member of that pair forces it to see both or
neither of \(y,z\). But if another pair meets \(w\)
then \(d\ge1\) and (1) forces **all** incidences to
have variation four. Then \(y,z\) cannot meet any
pair. Thus \(y,z\) have identical sets of old pairs.
If that set has size at least two the same argument
again excludes both incidences. So \(y,z\) could be
promoted, a contradiction.

By (1) and (2) there is therefore a unique large
component, meeting just one pair \(i\), with
\[
 L_i(B)=8,\qquad v_3(B)-8v_2(B)=-4,\qquad
 d=0,\quad \rho=t,\quad x_j\in\{1,2\}\ \text{for all }j.          \tag{3}
\]
Write \(T=T_i(B)\). There are no twins in \(B\) on the
same side of the partition \(T,B\setminus T\), since
these would be promotable. In particular \(B\) has
a degree-two vertex. Otherwise the second consequence
of (2) makes \(T\) a two-element set. The two members
are twins by the equal counts at every vertex outside
\(T\), a contradiction.

Take a degree-two vertex \(w\) with neighbors \(y,z\).
They must be distinguished by \(T\), say \(y\in T\)
and \(z\notin T\). Also \(w\in T\) by the same parity
at nonneighbors used above. By (2) and the two facts
about degree two, both twins have degree four. Put
\[
    \chi={\bf1}_{y\sim z},\qquad S=N_B(y)\setminus\{w,z\},
                    \qquad |S|=3-\chi .
\]

### Removing the two neighbors in the positive diagram

Consider the positive diagram on \(B\) alone. There
\(y,z\) are twins. Insert the opposite-sign pair
\(s,s'\) as in the word construction, using \(y,z\)
as the sole pair. We may do this in the positive
diagram regardless of their different attachments
in the original diagram. Its polynomial is unchanged
and its \(x\) is two. Apply the
[general derivative identity](jones-positive-comparison.md#a-cycle-rank-obstruction)
to this diagram. Its left side is
\(v_3(B)-8v_2(B)+4=0\). Thus every incidence of
\(\{y,z\}\) with a remaining component having edges
has variation four.

In \(B-\{y,z\}\) the only isolate is \(w\).
Indeed any other isolate would have the same neighbors
as \(w\), hence would also have to lie in \(T\).
This would give two promotable twins. Each remaining
component with edges meets \(S\) by connectivity and
must meet it at least twice by (2). Thus there is just
one such component \(B'\), and all vertices of \(S\)
have degree two in \(B'\).

If \(|S|=2\), its members are twins in \(B'\), since
every vertex outside \(S\) sees both or neither.
They remain twins in \(B\), so exactly one lies in
\(T\). But \(z\notin T\) sees \(w,y\) and this one
member of \(S\) in \(T\), contrary to evenness.
Hence \(\chi=0\) and \(|S|=3\).

Now \(B'\) has at most four vertices. In a larger
component the three vertices of \(S\) would be pairwise
nonadjacent by the degree-two facts, giving variation
six instead of four. A triangle \(B'\) is also impossible,
as three twins would include two with the same membership
in \(T\). Thus \(B'\) is a square. Let \(a,b\) be the
opposite vertices of the square in \(S\), \(c\) the
third member of \(S\) and \(d'\) the fourth vertex.
The twins \(a,b\) are distinguished by \(T\), say
\(a\in T\) and \(b\notin T\). Now \(d'\in T\) by
parity at \(d'\), and \(c\notin T\) by parity at \(z\).

We have proved the following complete description of
the remaining component. Rename \(d'\) as \(d_0\).
\[
 \begin{split}
    N_B(w)&=\{y,z\},\qquad N_B(d_0)=\{a,b\},\\
    N_B(y)=N_B(z)&=\{w,a,b,c\},\\
    N_B(a)=N_B(b)&=\{d_0,y,z,c\},\\
                         T&=\{w,y,a,d_0\}.                      \tag{4}
 \end{split}
\]
Here \(c\) sees \(y,z,a,b\). We also obtain \(v_2(B)=3\)
by [removing degree-four twins](jones-positive-comparison.md#removing-two-crossings-at-once),
which decreases \(v_2\) by two and leaves a square
and an isolate.

## Summing the seven crossings

If there is no large component, apply the
[overlap theorem](jones-overlapping-pairs.md).
Otherwise use (3). As \(d=0\), the component links
form a tree. All other outside components with edges
can be replaced by leaves or paths as in the
[component argument](jones-pair-components.md).
Every nonedge in an isolated outside support occurs
exactly twice as a two-element support, since a
larger support with a missing edge would force a
cycle of links. Use a two-edge path for each such
link. Ignore (4) for the moment, keeping \(x_i\)
fixed. The graph on pairs now has \(n\) vertices,
\(m\) edges, is connected and has just bridges and
\(t\) triangles as blocks. Its remaining ordinary
outside labels are supported on cliques. Put
\(r_j=x_j-1\). These numbers are zero or one, with
\[
           \sum_j x_j=m-3,\qquad \sum_j r_j=t-4.                \tag{5}
\]
Indeed \(v_2(B)=3\) is the only contribution still
missing in the [second coefficient count](jones-sparse-triangle.md#interlacing-positives-outside-the-pairs).
The replacements preserve \(m-n+1=t\) for the final
connected graph.

### The two conditional weights

Use the [color formula](jones-sparse-cycles.md#summing-out-one-coordinate-per-pair).
Put
\[
 X=-e^h,\quad q=2-X-X^{-1},\quad C=(1-X^2)/q,\quad
 H=C+X^2,\quad B_1=(q-1)C,\quad
 \lambda(v)=X^{{\bf1}_{v\ne0}},\quad\psi(v,z)=(-1)^{v\cdot z}.
\]
Condition on the color \(u\) at \(\beta_i\). Take
four more coordinates \(Y,W,A,D\) on \(y,w,a,d_0\)
in (4). The other labels are
\[
            z:Y+u,\quad b:A+u,\quad c:W+D .
\]
They have the prescribed pairings with every crossing.
On \(Y,W,A,D\) the interlacement matrix is that of the
path \(W,Y,A,D\). Its inverse has edges \(YW,AD,WD\).
The old coordinate \(\alpha_i\) pairs to all four,
so in the inverse matrix the additional edges out
of \(\beta_i\) go to \(Y,A\), by multiplication of
the all-ones vector by that inverse. The old block
of the inverse is unchanged by alternation. Adding
the outer products of the seven labels leaves exactly
the two new edges \(YW,AD\) in the character form.
The \(u\) diagonal is even after accounting for the
four incidences, and the bipartition puts \(Y,A\)
with \(u\), and \(W,D\) on the opposite side.
These formulas also work with the
[extra coordinates for formal pairs](jones-pair-components.md#why-the-enlarged-color-sum-is-valid).

The desired factor, including the four site powers
at \(i\), is
\[
 \frac{\lambda(u)^{-4}}{q^2}
 \sum_{Y,W,A,D}
 \lambda(Y)\lambda(Y+u)\lambda(A)\lambda(A+u)
 \lambda(W)\lambda(D)\lambda(W+D)\psi(Y,W)\psi(A,D).
\]
Call its values \(U,V\) at zero and active \(u\)
respectively. They are
\[
\begin{split}
 U&=X(H+B_1X)^2+(1-X)\big(H^2+(q-1)C^2 X^2\big),\\
 V&=X^{-4}\left[X(F+sRX)^2+(1-X)(F^2+sR^2X^2)\right],\\
 R&=2X(1-X)/q,\qquad F=X^2+R,\qquad s=q/2-1 .
\end{split}                                                       \tag{6}
\]
Indeed the \(Y\) sum divided by \(q\) at \(u=0\)
gives \(H,C\) according as \(W\) is zero or active.
For active \(u\) it gives
\[
        X^2{\bf1}_{W=0}+X(1-X)(1+\psi(u,W))/q .
\]
The second term is \(R\) on the orthogonal hyperplane
and zero outside, with \(s\) active colors on that
hyperplane. The \(A\) sum works identically. Separate
off the diagonal \(W=D\) to obtain (6).

### The correction in degrees four and five

Use the [centered expansion](jones-many-triangles.md#the-reduced-color-sum)
with
\[
    Z=H+B_1X^2,\qquad P=B_1X^2/Z,\qquad
    M=(H+B_1 X^4)/Z^2 .
\]
For a mark value \(r=r_i\in\{0,1\}\) put
\(P_r=PX^{2r}/(1+P(X^{2r}-1))\).
By (5) the scalar before the extra factor is
\(Z^{-3}M^{t-4}\). Averaging the factor at \(i\)
against the weight including its mark, and taking
out the usual \(M^t\) for the triangles, leaves
\[
 \frac{U+P_r(V-U)}{Z^3 M^4}
    =1-(36+24r)h^4-(294+216r)h^5+O(h^6).                         \tag{7}
\]
For verification the two rows of (6) expand as
\[
\begin{split}
 U&=1-9h^2-30h^3-243h^4/4-185h^5/2+O(h^6),\\
 V&=1-h^2-2h^3-25h^4/12-3h^5/2+O(h^6).
\end{split}
\]
In particular \(V/U=1+8h^2+28h^3+O(h^4)\).

The remaining centered insertion at \(i\) changes from
\(g(I-P)/(1+Pg)\), with \(g=X^{2r}-1\) and \(I\) the
indicator of activity, to the same expression with
\(g=X^{2r}V/U-1\). Its difference is
\((8h^2+O(h^3))(I-P)\). By the
[order bound for selected terms](jones-sparse-triangle.md#which-terms-survive),
only two interactions contribute through degree five.

* A triangle through \(i\) gives \(8\cdot6=48\) in
  degree five, since its leading centered product has
  coefficient six with all three colors active.
* An edge to a mark gives \(-48\) in degree five,
  since the centered edge transports \(I-P\) with
  eigenvalue \(2h+O(h^2)\), the mark starts with
  \(2h(I-P)\) and \(P(1-P)=-3h/2+O(h^2)\).

In particular the length correction on one edge and
the restoration of a triple already cost four orders
before this insertion. Neither affects these two terms.

## Finishing the estimate

Use \(\mathcal D=c_5-6c_4\). Root the tree of blocks
at \(i\). Let \(a,b\) now count incident blocks of
values \(1,-1\), where a block has value its triangle
indicator minus the sum of its other vertex marks.
The total change from (7) and the insertion is
\[
                        -78-72r+48(a-b).
\]
The ordinary interaction at the root is
\(12(a+b-(a-b)^2)\). Including the new linear term,
\[
   12(a+b-(a-b)^2)+48(a-b)\le 9a+15b+55 .
\]
Indeed \(51s-12s^2\le55\) at \(s=a-b\).
The right side is at most \(24(a+b)+55\) for an
unmarked root.

Thus the [ordinary block bounds](jones-triangle-tree.md#distributing-the-interaction-at-a-vertex)
apply unchanged, charging the root's child blocks
the usual amounts and retaining the extra 55.
All vertex values are zero or one. After subtracting
24 per marked child, every triangle contributes at
most \(-33\), and every bridge at most zero. Restore
the \(t-4\) marks to get
\[
            c_5-6c_4\le -78-72r+55-33t+24(t-4)<0 .
\]
This excludes Jones one for the exceptional component
too and proves the theorem.

For the corollary, promotions preserve the number of
triangles and the polynomial. The seven-vertex case
just treated and the [overlap case](jones-overlapping-pairs.md)
already give strict fifth-order inequalities. In the
[remaining cases](jones-pair-components.md#replacing-the-links)
the leaf, path and star substitutions preserve the
triangle count. The cases requiring a correction for
a nonclique triple have a strict fifth-order bound.
The [upper rank proof](jones-many-triangles.md) and
the [sharp lower rank bound](jones-triangle-tree.md#a-congruence-and-the-sharp-threshold)
therefore give the assertion.

## Realization and checks

The seven-vertex case does occur. For a pair named
0 use the word
\[
           c\,w\,z\,0\,y\,w\,d_0\,a\,0\,b\,d_0\,c\,y\,z\,b\,a .
\]
At 0 attach four triangles by replacing one visit
each time by \(j\,k\,0\,s\,j\,k\,s\) with fresh names.
Use the [pair replacement](jones-sparse-cycles.md#examples-in-every-order-from-four-on)
on 0 and all \(j,k\), with internal bits zero and
negative lengths 18 at 0 and three elsewhere.
Keep all other crossings positive. This 71-crossing
classical diagram has
\[
                 V(e^h)=1-60h^4-654h^5+O(h^6).
\]

The [checker](../scripts/jones-pair-twins.py) verifies
the plane test, compares (6) with the full binary sum
at two site exponents, checks (7) and sums the attached
triangles conditionally for the example and a variant
with a marked root. It also checks promotion of both
types of twins and compares two longer positive chains
with the ordinary polynomial recursion. The
[diagram command](../scripts/jones-sparse-cycles.py)
performs the reduction on the graph, keeping original
crossing names.

~~~sh
python3 -S scripts/jones-pair-twins.py
python3 -S scripts/jones-sparse-cycles.py --self-test
~~~

[Lean](../Proofs/JonesPairTwins.lean) checks local
arithmetic in the reductions and the final bound.
The theorem is a paper proof. For shared edges see
the [2-tree block estimates](jones-two-tree-blocks.md).
