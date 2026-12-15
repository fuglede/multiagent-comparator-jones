# Jones detection from the derivative at the fourth root of unity

Take a knot diagram after [erasures](jones-seifert-flow.md#simplifying-the-actual-knot).
Suppose the remaining graph is nonempty and all crossing
totals are even. Give a vertex of the interlacement graph
weight \(n_v\), **half** its signed total. We give an
obstruction using just the parities of these integers,
valid with arbitrary dependencies, lengths and signs.

**Detection theorem (paper).** Work on any connected
component of the interlacement graph. Take the graph \(G\)
induced by the vertices of **odd weight**. Before applying
the following tests one can repeatedly delete isolates and
pairs of vertices of \(G\) with the same neighbors.
Each of the following excludes Jones one.

* The resulting graph is a nonempty connected tree without
  duplicate neighborhoods.
* It is a cycle of length at least six.
* It consists of \(k\ge3\) internally disjoint paths joining
  two vertices, with no duplicate neighborhoods. The lengths
  are unrestricted, including the possibility of a direct edge.
* The original component, before keeping just odd weights,
  is a [cycle with a square on each edge](jones-cycle-squares.md)
  of base length \(2l\ge6\), with **all central weights odd**.
  The private weights are arbitrary nonzero integers.

A formula below treats arbitrary assemblies of these graphs
at vertices. Different pieces can cancel in the derivative,
so use the total within one original component. In the last
case the absolute imaginary part of the logarithmic derivative
is at least \(2^{l+1}-4l\).
For arbitrary graphs with cycles a [sharp congruence](#a-short-cycle-congruence-for-every-bipartite-graph)
uses just degrees and counts of cycles shorter than one and
a half times the girth.
The [incidence graph formula](jones-polygon.md) gives
detection for every polygon dissection with an odd number
of bounded faces, or with at most one triangular end face.
The [real second logarithmic derivative](jones-polygon-second.md#separating-the-weights-from-the-graph)
compares a weighted edge sum with the second derivative of
the graph polynomial, for arbitrary even totals.

## The two parts of the derivative

For the Jones factor \(V\) of one original component write
\[
             \mathcal L=\left.\frac{d}{dz}V(\mathrm i e^z)
                         \right|_{z=0}/V(\mathrm i) .
\]
Use the [tree rank expression](jones-common-divisor.md#a-polynomial-with-many-prescribed-roots)
\[
      Z(D,y)=\sum_S D^{-\rho(S)}
               \prod_{v\in S}(1-y_v)\prod_{v\notin S}y_v,
       \qquad D=2+t+t^{-1},\quad y_v=t^{2n_v}.
\]
Here \(\rho\) is the binary rank of the rectangular
adjacency matrix between the two parts restricted to \(S\).
As in that proof, Jones one for the knot requires each
original component factor to be one. At \(t=\mathrm i\)
we have \(D=2\) and \(y_v=(-1)^{n_v}\). Denote by \(Z_G(D)\)
the result of fixing the \(y\)'s at these signs. Vertices
of even weight disappear, while the others have \(y=-1\).

Write \(d_o(v)\) for the number of odd-weight neighbors of
a vertex in the original component. Then
\[
 \begin{aligned}
 V(\mathrm i)&=Z_G(2)=(-1)^{|E(G)|},\\
 \operatorname{Re}\mathcal L&=2\sum_{d_o(v)\text{ odd}}n_v,\\
 \operatorname{Im}\mathcal L&=2Z'_G(2)/Z_G(2).
 \end{aligned}                                                    \tag{1}
\]
The real sum uses **all** vertices of the original component.
Only the imaginary part and value use the smaller graph
alone. A pair of identical neighborhoods can be deleted in
\(Z_G\) since the two nonselection weights multiply to one
and all nonempty selections have the same rank effect.

For a proof put \(D=2^j\) and assign colors in
\(\mathbb F_2^j\). The [Fourier expression](jones-square-detours.md#a-fourier-calculation-for-one-cycle)
uses a factor \(W(a,b)=(-1)^{a\cdot b}\) on each edge
and \(y_v[a=0]+(1-y_v)/D\) on each vertex. Sum products
over all assignments. This gives \(Z\) by averaging
characters on one side of the bipartition. At \(D=2\)
the vertex factor forces color \(n_v\bmod 2\).
Changing \(y_v\) along the specified curve has derivative
\(n_v\) on the forced color and \(-n_v\) on the other.
Changing that color multiplies the product by
\((-1)^{d_o(v)}\). This proves the first two equations.
The remaining derivative comes from \(D'(0)=2\mathrm i\).
This gives the last equation of (1). When only \(G\)
remains the vertex factor is
\[
                       f(a)=2/D-[a=0].
\]

## An additive graph invariant

Write \(e_0(G)\) for the number of even-degree vertices,
counting isolates. Define
\[
      K(G)=Z'_G(2)/Z_G(2)+e_0(G),\qquad
      P(G)=K(G)+|E(G)|-|V(G)|.
\]
We allow parallel edges for the following proof. Each
contributes a factor \(W\), so their parity gives the
adjacency matrix for \(Z_G\). Degrees and edge counts use
all copies.

Both quantities add under disjoint unions. If \(G\) is
obtained by identifying one vertex in \(H_1\) with one in
\(H_2\), then
\[
           K(G)=K(H_1)+K(H_2)-1,\qquad
           P(G)=P(H_1)+P(H_2).                                \tag{2}
\]
In particular \(P\) adds over the cyclic blocks. Single
vertices and single edges have \(P=0\) by direct evaluation.
Thus forests have \(P=0\).

To prove (2), omit the factor at the joining vertex \(v\)
and condition on its color. On either piece the resulting
sum depends only on whether this color is zero. Indeed
an invertible change of coordinates on the color space
on one side, with the inverse transpose on the other,
preserves every edge sign and moves any nonzero color to
any other. The zero-color sum is \(Z_{H_i-v}\). Write
\(Y_i\) for the common nonzero-color sum and \(f_0=2/D-1\).
Then
\[
      Z_{H_i}=f_0 Z_{H_i-v}+(1-f_0)Y_i,\qquad
      Z_G=f_0 Z_{H_1-v} Z_{H_2-v}+(1-f_0)Y_1Y_2 .
\]
Eliminating \(Y_i\) gives a rational identity since the
calculation works for infinitely many \(D\). At 2,
\(f_0=0,\ 2 f'_0=-1\), and
\(Z_{H_i-v}/Z_{H_i}=(-1)^{d_i}\) where \(d_i=\deg_{H_i}v\).
Thus the logarithmic derivative \(Z'/Z\) at 2 of the union
minus those of the two pieces is
\(-\tfrac12(1-(-1)^{d_1})(1-(-1)^{d_2})\).
Adding the change in \(e_0\) proves (2).

## Inserting three edges

Let \(u,v\) lie on opposite sides in a bipartite graph
\(H\). Add the path \(u,x,y,v\) on two new internal
vertices, obtaining \(J\). Let \(H'\) toggle a single
edge \(uv\), either adding one or removing one if present.
Then
\[
                         K(J)=1-K(H)+2K(H').                   \tag{3}
\]
Indeed for fixed colors \(a,b\) at \(u,v\), summing the
three edge factors over \(x,y\) with their weights \(f\)
gives
\[
             1-2[a=0]-2[b=0]+(4/D)W(a,b).
\]
It follows that
\[
        Z_J=Z_H-2f_0(Z_{H-u}+Z_{H-v})+(4/D)Z_{H'} .
\]
Again this holds identically by specializing to powers of
two. At 2, both \(Z_{H'}\) and \(Z_J\) equal \(-Z_H\).
Writing \(s_w=(-1)^{\deg_H w}\), the even-degree count in
\(H'\) is \(e_0(H)-s_u-s_v\), and that in \(J\) is two
more. Differentiating gives (3).

In particular, replacing any edge \(e\) of \(G\) by a
three-edge path, with result \(G^+\), gives
\[
                     P(G^+)=2P(G)-P(G-e).                      \tag{4}
\]
Use (3) with \(H=G-e,\ H'=G\). A cycle of length two
has \(P=2\) by its two parallel edges, so a cycle of
length \(2l\) has \(P=2^l\) by (4). Thus **every cactus**,
a graph in which no edge belongs to two simple cycles,
satisfies
\[
 \boxed{\quad \operatorname{Im}\mathcal L
    =2\left(c(G)-e_0(G)+
           \sum_C(2^{|C|/2}-1)\right).\quad}                    \tag{5}
\]
Here \(c(G)\) counts components. In particular a cycle
of length \(2l\ge6\) gives \(2(2^l-2l)>0\).
A connected tree gives \(2(1-e_0)\). For two vertices
this is two. A larger tree without duplicate neighborhoods
has at least two degree-two vertices. Indeed it has at
least two more leaves than vertices of degree at least
three, and the leaves must have distinct neighbors.
This proves the first two tests.

## Any number of parallel paths

Let the \(k\) paths have lengths \(l_1,\ldots,l_k\) of
common parity \(\epsilon\in\{0,1\}\). Put
\(x_i=2^{\lceil l_i/2\rceil}\). Then
\[
 P(G)=\frac{\prod_i(1-x_i)-1+\sum_i x_i}{1+\epsilon},
 \qquad
 \frac12\operatorname{Im}\mathcal L
       =P(G)-\sum_i l_i+2-2[k\text{ even}].                    \tag{6}
\]
The right side for \(P\) is affine in each \(x_i\).
Deleting a path corresponds to setting \(x_i=0\). Thus when
one length is increased by two, the expression satisfies
(4). Indeed deleting **one edge** of that path leaves
only pendant trees from it, immaterial by (2). For odd
lengths the starting graph has \(k\) parallel edges. Its
\(Z\) is that of an edge or the empty interaction according
to parity, so \(P=k-[k\text{ odd}]\). For even lengths
start with \(k\) paths of length two. Their internal
vertices have identical neighborhoods and cancel in pairs
in \(Z\). This gives \(P=2(k-[k\text{ odd}])\).
In both cases this agrees with all \(x_i=2\), completing
the induction. Degree and vertex counts give the second
equation.

For \(k\ge3\) and no duplicate neighborhoods there is at most
one \(x_i=2\), by simplicity in the odd case and the twin
condition in the even case. All others are at least four.
For odd \(k\),
\(\prod(x_i-1)\ge\sum x_i-1\).
For even \(k\ge4\),
\(\prod(x_i-1)\ge\sum x_i+1\).
Check the first at \(2,4,4\), the second at \(2,4,4,4\).
Increasing an entry preserves either bound, as does adjoining
another entry of size at least four since the product before
adjoining is at least nine. Thus odd \(k\) gives \(P\le0\)
and a strictly negative imaginary part. Even \(k\) gives
\(P\ge 2\sum x_i/(1+\epsilon)>\sum l_i\), using
\(x_i\ge l_i\) for even lengths and \(x_i>l_i\) for odd
ones. This proves the third test.

## Squares on a cactus

Start with a cactus \(H\) and mark an arbitrary set \(S\)
of its edges. On each marked edge \(uv\) keep that edge
and add a private three-edge path between \(u,v\).
For the resulting graph \(J\),
\[
 K(J)=c(H)+3|S|+\sum_C
        \left((-1)^{|S\cap C|}2^{|C|/2}-1\right),               \tag{7}
\]
where the cycles are those of \(H\). Prove this by induction
on the marks. With no marks use (5). For a new mark on \(e\),
apply (3) with \(H'\) coming from deleting \(e\) from the
original cactus and keeping all previous marks. Deleting a
bridge raises the component count by one, so (3) adds three.
Deleting a cycle edge removes its cycle and preserves every
other one. Thus (3) adds three and reverses the sign of
the corresponding power of two, proving (7).

For the last detection test suppose all central weights are
odd on a cycle of length \(2l\). Its odd graph is the base
cycle with squares wherever both private weights are odd.
A single odd private weight on an edge adds a leaf instead.
If there are \(j\) squares and \(e\) even-degree central
vertices, then by (2) and (7)
\[
                 \tfrac12\operatorname{Im}\mathcal L
                       =j-e+(-1)^j2^l .
\]
Both \(j,e\) are in \([0,2l]\), proving the claimed bound.
If some central weight is even, the base cycle is broken.
The surviving odd graph then consists of trees and squares
joined at vertices, possibly with isolated vertices, so
(5) applies directly.

## A short-cycle congruence for every bipartite graph

**Theorem (paper).** Let \(G\) be any finite simple bipartite graph
with girth \(2g\). Then
\[
  \boxed{\quad P(G)\equiv
      \sum_{C:\ |C|<3g} 2^{|C|/2}
                  \pmod {2^{\lceil 3g/2\rceil}}.\quad}           \tag{8}
\]
Count each simple cycle once, with no restriction on overlaps.
Equivalently, if Jones is one, the integer
\[
             |E(G)|-\#\{v:\deg_G(v)\text{ odd}\}                \tag{9}
\]
must agree with this sum to the indicated modulus, by (1).
In particular (9) must be divisible by \(2^g\), and the quotient
must have the parity of the number of shortest cycles. This
applies within each original component to its entire odd graph,
also after any permitted twin deletions. The modulus in (8) is
best possible in every girth.

For example, take the [incidence graph of a triangulated pentagon](jones-four-moments.md#overlapping-cycles-and-a-strictly-fourth-order-example).
There are fourteen edges and two odd degrees. Three triangles
and two quadrilaterals in the pentagon give all the cycles of
length six and eight in the graph. Then (9) is twelve while
\(P\equiv 3\cdot8+2\cdot16\equiv24\bmod32\).
Thus the imaginary part in (1) is \(24\bmod64\).
This works for **every** choice of odd half-lengths, including
opposite weights at the odd-degree vertices giving real part zero.

### Expansion over edge sets

Use a fixed ambient vertex set and define
\[
  a(F)=\sum_{A\subseteq F}(-1)^{|F|-|A|}P(A),\qquad
  P(G)=\sum_{F\subseteq E(G)}a(F).
\]
Here \(P(A)\) uses the graph with edge set \(A\). Isolates
can be discarded since their contribution to \(P\) is zero.
If \(F\) splits into nonempty edge sets on vertex sets meeting
in at most one vertex, then \(a(F)=0\). Indeed (2) splits
every term of the alternating sum into two parts, each
independent of all choices in the other set. Also \(a\)
vanishes for forests. For a cycle \(C\), every proper subset
is a forest, so \(a(C)=2^{|C|/2}\).

We bound the other coefficients. For a cyclic block \(F\)
on parts \(L,R\), write \(m=|F|\) and let \(\Delta_R\)
be the largest degree on \(R\). We claim
\[
                  2^{|R|+\Delta_R-2}\mid a(F),                  \tag{10}
\]
and likewise on \(L\). Work on the support of \(F\), which
has minimum degree two. In the definition of \(P\), the edge
and vertex counts and each even-degree indicator depend on
strictly fewer than all \(m\) edges. So only the logarithmic
derivative contributes to \(a(F)\). Its denominator is
\(Z_A(2)=(-1)^{|A|}\), cancelling the alternating sign.
Consequently
\[
               a(F)=(-1)^m\left.\frac d{dD}
                         \sum_{A\subseteq F} Z_A(D)\right|_{D=2}.
\]

At \(D=2^j\), summing over \(A\) replaces each edge sign by
one plus that sign, twice the indicator of orthogonality.
Fix colors on \(L\). For \(v\in R\) write \(r_v\) for the
dimension spanned by the colors of its neighbors. The sum
of \(f\) over all allowed colors at \(v\) is
\(2^{1-r_v}-1\). Group the assignments on \(L\) by the
kernel of the linear map sending the coordinate vectors of
\(\mathbb F_2^L\) to their colors. For each kernel of
codimension \(b\), the ranks \(r_v\) and number \(h\) of
zero colors on \(L\) are fixed. Its contribution to
\(\sum_A Z_A(D)\) is
\[
     2^m (2/D-1)^h(2/D)^{|L|-h}
       \prod_{i=0}^{b-1}(D-2^i)\prod_{v\in R}(2^{1-r_v}-1).
\]
Indeed the first product counts injections from the quotient.
As before this proves a rational identity in \(D\).

For \(b=0\) the derivative vanishes since \(h=|L|\ge2\).
For \(b=1\) a neighbor of any nonzero color has \(r_v=1\),
so its factor vanishes identically. For \(b\ge2\) the product
has a factor \(D-2\). Thus a nonzero derivative requires
\(h=0\) and every \(r_v\ge2\). Differentiating the product
at two leaves exactly \(b-2\) factors of two, one from
each \(2-2^i\) with \(i\ge2\). The resulting term has
two-adic valuation
\[
        m+b-2-\sum_v(r_v-1)
           = |R|+b-2+\sum_v(\deg_F v-r_v).
\]
Since \(r_v\le b\), the deficiency from just one vertex of
degree \(\Delta_R\) suffices for (10).

### Why the cutoff is sharp

A cyclic block other than a cycle contains three internally
disjoint paths between two distinct vertices. Indeed, take
a cycle and a chord if one exists. Otherwise some component
outside the cycle attaches at two or more vertices, giving
the third path. Each pair of paths makes a cycle of length
at least \(2g\). Adding the three inequalities gives total
path length at least \(3g\), hence \(|L|+|R|\ge3g-1\).
Also \(\Delta_L+\Delta_R\ge5\).
The two exponents in (10) thus sum to at least \(3g\),
so one is at least \(\lceil 3g/2\rceil\).
This leaves precisely the cycle terms of (8) modulo that
power of two.

For three paths all of length \(g\ge2\), (6) gives
\[
                P=3\cdot 2^g-2^{\lceil 3g/2\rceil}.
\]
The three cycles contribute just the first term. This
proves sharpness.

### Counting the short cycles

The congruence uses polynomially many operations. To count
walks from a fixed root without immediate reversals, extend
the counts by one edge, then subtract the extensions ending
in a reversal. At an endpoint \(v\) the latter are the counts
two steps earlier times \(\deg v-1\), or times \(\deg v\)
at step two. The first positive return length over all roots
equals the girth. Indeed any such return contains a cycle.
It suffices to go up to the number of vertices, cutting
the upper limit to strictly less than \(3/2\) times each
return length found.

Of the length \(k\) returns, remove those reversing across
the join between last and first steps. Write \(w_k(v)\) for
all length \(k\) returns at \(v\) without immediate reversals,
and \(t_k\) for the total removed over all roots. Then
\[
         t_2=0,\qquad
         t_k=t_{k-2}+\sum_v(\deg v-2)w_{k-2}(v)
                    \quad(k=4,6,\ldots).
\]
Indeed an inner return can be extended at both ends by the
same edge in \(\deg v-2\) ways with one more possibility if
its two end edges coincide. Any remaining closed walk with
a repeated vertex splits into two positive returns, each
containing a cycle. Thus below twice the girth all remaining
walks are simple cycles. Divide their number by \(2k\) for
the starting point and direction.

## Checks

The [checker](../scripts/jones-at-i.py) uses fundamental
cycles of a spanning forest to find blocks. It merges the
edges of each fundamental cycle. A simple cycle cannot cross
the resulting partition because it is a binary sum of
fundamental cycles and is minimal on its support. Within
a block the checker tries the parallel-path formula, the
[series and parallel rules](jones-polygon.md#computing-the-formula-on-knot-diagrams)
for incidence graphs, the cactus formula and removal of private squares. It
recognizes only some presentations of (7), protecting a
marked edge from later removals. When needed it tries again
after deleting twins and isolates. An unrecognized imaginary
part is reported as null, together with the residue from
(8) on the graph after twin deletion. The value and real
derivative in (1) are still tested.

~~~sh
python3 -S scripts/jones-at-i.py --self-test
python3 -S scripts/jones-at-i.py --gauss $(python3 -S scripts/jones-cycle-arcs.py --family 5 --gauss)
~~~

The tests compare the graph formulas with the defining
rank sum on small graphs, including the pentagon and the
sharp cases of (8) for \(g=2,3,4,5\), then compare both parts of the
derivative with full Jones polynomials on knot diagrams.
[Lean](../Proofs/JonesAtI.lean) checks the scalar identities
in the joining and path recurrences, the product bounds and
the exponential inequality in the square test, as well as
the inequalities giving (10) and the cutoff. The color model,
the derivative calculation and the graph results are paper
arguments.
