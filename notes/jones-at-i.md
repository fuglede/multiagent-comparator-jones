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

## Checks

The [checker](../scripts/jones-at-i.py) uses fundamental
cycles of a spanning forest to find blocks. It merges the
edges of each fundamental cycle. A simple cycle cannot cross
the resulting partition because it is a binary sum of
fundamental cycles and is minimal on its support. Within
a block the checker tries the parallel-path formula, then
the cactus formula, then removal of private squares. It
recognizes only some presentations of (7), protecting a
marked edge from later removals. When needed it tries again
after deleting twins and isolates. An unrecognized imaginary
part is reported as null. The value and real derivative in
(1) are still tested.

~~~sh
python3 -S scripts/jones-at-i.py --self-test
python3 -S scripts/jones-at-i.py --gauss $(python3 -S scripts/jones-cycle-arcs.py --family 5 --gauss)
~~~

The tests compare the graph formulas with the defining
rank sum on small graphs, then compare both parts of the
derivative with full Jones polynomials on knot diagrams.
[Lean](../Proofs/JonesAtI.lean) checks the scalar identities
in the joining and path recurrences, the product bounds and
the exponential inequality in the last test. The color model,
the derivative calculation and the graph results are paper
arguments.
