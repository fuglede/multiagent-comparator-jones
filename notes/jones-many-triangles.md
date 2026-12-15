# A fifth-order obstruction for arbitrarily many triangles

Consider a classical knot diagram in which every negative
crossing interlaces exactly two crossings, both positive.
Use the [reduction and notation for pairs](jones-sparse-negative.md#the-remaining-graphs).
The distinct negative neighborhoods are disjoint pairs
\(H_i\). Join two pairs by an edge in \(G\) when their
members interlace. Let \(J\) be the interlacement graph
induced on the positive crossings outside the pairs.
Write
\[
  t=\#\{\text{triangles of }G\},\qquad
  \rho=\dim_{\mathbb F_2} H_1(G),\qquad
  V_K(e^h)=1+\sum_{j\ge2} c_jh^j .
\]

**Theorem (paper).** Suppose the interlacement graph and
\(G\) are connected, there are no opposite-sign equal
rows, and each component of \(J\) has at most four vertices.
Suppose \(t\ge1\) and no two triangles share an edge.
Then
\[
          \rho=t+1,\quad c_2=c_3=0
             \quad\Longrightarrow\quad c_5-6c_4<0 .              \tag{1}
\]
In particular Jones one requires **\(\rho=t\)** under
these hypotheses. Indeed edge-disjoint triangles give
\(\rho\ge t\), and the [cycle rank bound](jones-positive-comparison.md#a-cycle-rank-obstruction)
already gives \(\rho\le t+1\).
The [lower rank proof](jones-triangle-tree.md) then
gives a sharp threshold of fourteen triangles for
detection by the first five coefficients when each
component of \(J\) with edges meets just one pair.

The number of triangles through a vertex, the lengths and
the number of components in \(J\) are unrestricted. For
\(t=1\) the [one-triangle theorem](jones-sparse-triangle.md)
gives detection at both ranks with arbitrary \(J\). Here
the difficulty is controlling the interactions of many
triangles. Two triangles meeting at a vertex give a
negative term in \(c_5\). Together with two-edge paths
this produces a square at each vertex, which bounds the
effect of concentrating many triangles at one place.

## The reduced color sum

Write \(n,m\) for the numbers of vertices and edges of \(G\).
Use \(S_z\) for the indices of pairs seen by \(z\in J\),
\(l_i\) for the number of such \(z\) seeing \(H_i\),
\(\chi_i\) for its internal edge bit and \(b_i\) for the
multiplicity of negatives seeing \(H_i\). Put
\[
                   x_i=(2\deg(i)+l_i+\chi_i-b_i)/2 .
\]
Assume the three conditions on the left of (1). In
[the nonnegative identity (10)](jones-positive-comparison.md#a-cycle-rank-obstruction)
every term vanishes. Thus each \(x_i\) is one or two,
each \(S_z\) is a clique, and each component of \(J\)
having an edge sees just one pair. Indeed \(G\) is
connected, so both the excess incidence count and the
nonedge count must vanish.

Those components are triangles or squares by even degrees
and the size bound. Each gives a [new leaf](jones-sparse-triangle.md#a-new-leaf-in-the-binary-calculation)
with \(x_p=2\), leaving the old \(x_i\)'s unchanged.
The four attachment types and basis changes there work
simultaneously. Distinct components have disjoint rows
on their own vertices and no interlacements with one
another. In particular the replacements of basis labels
by their sums act on disjoint pairs of labels, even if
the components see the same \(H_i\). Each component had
\(v_2=1\). Hence \(v_2=0\) now reads \(\sum x_i=m\)
using the enlarged \(n,m,G\). Each leaf added one edge
and one vertex, so \(m-n=t\). Call a vertex **marked**
if \(x_i=2\), and put \(r_i=x_i-1\). There are exactly
\(t\) marks.

Every remaining outside label uses an edge or a triangle.
Indeed singleton sets on the old pairs are excluded by
the equal-row hypothesis, the new leaf lengths already
include labels on that leaf alone, and \(G\) has no
four-clique. For edge \(e=ij\) let \(a_e\) count the
sets containing \(i,j\), including triples. The
[binary bipartition](jones-sparse-triangle.md#the-two-ways-to-pay-for-a-triangle)
gives zero or odd \(a_e\), with evenly many zeros on
each cycle. At a triangle \(\Delta\) put
\[
 k=\#\{z:S_z=\Delta\},\quad A=\sum_{e\subset\Delta}a_e,\quad
 b=A-2k,\quad w=\sum_{i\in\Delta}r_i .
\]
Thus \(b\) is odd, \(b\ge1\) and \(b\ge k\).

Use [the centered color sum](jones-sparse-triangle.md#a-centered-form-of-the-color-sum)
with
\[
 X=-e^h,\quad q=2-X-X^{-1},\quad C=(1-X^2)/q,\quad
 H=C+X^2,\quad B=(q-1)C,\quad Z=H+BX^2,\quad Z_2=H+BX^4 .
\]
The product measure gives mass \(H/Z\) at zero and
\(CX^2/Z\) at each nonzero color. Put \(I={\bf1}_{y\ne0}\),
\(P=BX^2/Z\) and \(g=X^2-1\). Temporarily replace each
triple by its three edges. In the expectation we have

* the scalar \((Z_2/Z^2)^t\), since \(Z^{n-m}=Z^{-t}\)
  and each mark has mean factor \(Z_2/Z\),
* at each mark the factor \(1+D\), with
  \(D=g(I-P)/(1+Pg)\),
* at each edge \(1+R_a+\gamma_a I(y)I(z)\) as in the
  linked calculation, with centered \(R_a\) and
  \(\gamma_a=O(h^2)\).

A term on \(v\) vertices has order at least
\(v+\#D+2\#\gamma\). An isolated \(D\) or an \(R\)-leaf
without \(D\) vanishes. Thus each nonzero connected
term costs at least three powers, and we only need one
connected term at a time through order five. The scalar
also differs from one first in order three. We can assign
one copy of it to each triangle.

## The two coefficients

Here and below the pair of entries in a contribution
means its coefficients in degrees four and five.

### Triangles and marks

For each triangle, its pure \(R\)-cycle together with
one scalar factor and the correction restoring its
\(k\) triples gives
\[
\begin{split}
 u_4&=3b-9,\\
 u_5&=-81-(3+3b/2)^2-\tfrac14\sum_{e\subset\Delta}\max(1,a_e)^2
                  +\tfrac32(k^2-(k\bmod 2)).                   \tag{2}
\end{split}
\]
To see this, the trace on an \(s\)-cycle is
\[
 T_s=L^s+(q-2)(q C^2 X^{-4})^{d/2}\prod_{a>0} M_a ,
\]
where \(d\) counts zero lengths on the cycle. Use
\[
\begin{split}
 L&=H(1-X^{-2})=2h+h^2+\tfrac43 h^3+O(h^4),\\
 M_a&=CX^{-2-2a}(1-X^a)
     =-2e^{-(1+3a/2)h}\tanh(h/2)\cosh(ah/2),\\
 qC^2 X^{-4}&=4e^{-2h}\sinh^2(h/2),\\
 Z_2/Z^2&=1-6h^3-27h^4-\tfrac{205}2 h^5+O(h^6).
\end{split}
\]
Multiplying the scalar by \(1+T_3\) gives (2) with
\(b=A,k=0\). For \(k>0\) expand the
[correction (9)](jones-sparse-triangle.md#restoring-three-element-sets)
to get
\[
         \left(-6k,\ 18k+9Ak-\tfrac{15}2 k^2
                               -\tfrac32(k\bmod2)\right).
\]
In detail the prefactor of the square bracket there is
\(-3h^3(1-3h)/8+O(h^5)\). Its first two terms inside the
bracket contribute \(16k h+(20k^2-24Ak)h^2\) in all
through degree two. The last contributes \(4(k\bmod2)h^2\).
This gives (2). The correction requires three active
colors and one extra order, with the distinct nonsumming
case gaining two orders from vanishing at \(q=4\).
Two corrections require at least five vertices and an
extra order. A single additional vertex can touch the
triangle by at most one edge, by edge disjointness.
An \(R\)-edge to that leaf integrates to zero. This
justifies the same local correction in the larger graph.

One \(D\) on the triangle gives \((12,90+6b)\) per mark.
Indeed [the trace with one insertion](jones-sparse-triangle.md#pure-cycles-and-vertex-factors)
is
\[
 \frac{g}{1+Pg}\big((1-2P)L^3+(1-P)(T_3-L^3)\big),
\]
giving \((12,90+6A)\). The correction for triples has
all colors active, hence contributes an additional
\(-12k\) at order five. Two \(D\)'s give \((0,24)\)
per pair on the triangle, since the leading term \(6h^3\)
uses only active colors and each insertion starts with
\(2h\) there. The total on the triangle is therefore
\[
        \left(u_4+12w,\ u_5+12w^2+(78+6b)w\right).               \tag{3}
\]
For each edge from a triangle vertex to a marked vertex
outside that triangle we get \((0,24)\), since transport
along the edge multiplies the one-insertion trace by \(L\).

### Edges and paths

Every simple path of length \(j=1,2\) with marked ends
contributes via
\[
                     P(1-P)L^j g^2/(1+Pg)^2 .
\]
This gives \((-12,-84)\) at length one and \((0,-24)\)
at length two. Longer paths or trees with at least three
leaves exceed the order limit.

Write \(Q_a=3(a^2-1)/4\) for \(a>0\), \(Q_0=0\).
For \(e=ij\) the terms selecting \(\gamma_a\) give
\[
       \left(Q_a,\ (2-a+2r_i+2r_j
                     -\tfrac83{\bf1}_{e\text{ in a triangle}})Q_a\right).
                                                                    \tag{4}
\]
This is the [row calculation](jones-sparse-triangle.md#a-positive-length-greater-than-one)
with one possible correction from each marked end.
At most one two-edge return path exists. The contribution
of (4) to \(c_5-6c_4\) is nonpositive.

### Other cycles and their intersections

The span of the triangles in the binary cycle space has
codimension one. Its only simple cycles are the triangles
themselves, since they are edge-disjoint. Take a shortest
nontriangle cycle \(C_*\), of length \(s\ge4\). It uses at
most one edge per triangle. Otherwise shortcut two edges
to one, which at length four would give a second triangle
on that edge. Any other nontriangle cycle is obtained by
replacing some edges of \(C_*\) with the other two sides
of their triangles. Indeed the symmetric difference consists
of whole triangles. A triangle using no edge of \(C_*\)
would be a separate cycle inside the new simple cycle,
which is impossible. In particular \(C_*\) is unique.

A square contributes
\[
             \left(18,\ 24-3\sum_{e\in C_*} a_e+36W_4\right),
               \qquad W_4=\sum_{i\in C_*}r_i,
\]
by \(T_4\) and its single insertions. Each pentagon
contributes \((0,30)\) by \(T_5\).

A connected simple graph of minimum degree two on at
most five vertices that is not a cycle has only two
possibilities here.

* Two triangles meeting at one vertex.
* A triangle and a square sharing an edge.

Indeed if there is a triangle, each outside vertex meets
at most one corner. Thus there must be two outside
vertices, adjacent and each linked to one corner.
Without a triangle an extra edge on a pentagon is
impossible. A square with a fifth vertex of degree at
least two would give another square.

For both graphs only the coefficient of degree five
matters. A zero color costs at least two powers there,
so all five colors must be active. At leading order
we may set \(q=4\) in the count by the
[regularity argument](jones-sparse-triangle.md#which-terms-survive).
On the three nonzero colors the leading \(R_a\) is
\(-2\) on unequal colors and zero otherwise for positive
odd \(a\). On a zero edge the same holds after permuting
the colors on one side of the binary bipartition by
\((u,v)\mapsto(v,u)\). This sends each nonzero vector
to the unique nonzero vector orthogonal to it. Positive
lengths have both ends on the same side, so the permutation
works on the entire graph. Each color has leading weight
\(-h/2\), and there are six edges. Multiply the number of
proper three-colorings by \((-1/2)^5(-2)^6=-2\).
The counts are \(3\cdot2\cdot2=12\) and \(6\cdot3=18\),
giving **\(-24\)** and **\(-36\)** respectively.

These exhaust the pure \(R\)-terms. With insertions,
a cycle needs at most four vertices and a tree needs
at least two marked leaves. The only possible extension
of a cycle by an edge is the marked leaf already counted
in (3)'s discussion.

## Bounding the interactions

Write \(B_i\) for the number of triangles through \(i\)
and \(d_i\) for its number of marked neighbors. Combine

* the marked vertices one step outside triangles,
* the pairs of triangles meeting at a vertex,
* the two-edge paths with marked ends.

Their total contribution in degree five equals
\[
  24\sum_i\left(B_i d_i-\binom{B_i}2-\binom{d_i}2\right)
                    -48\sum_\Delta w
   = F-48\sum_\Delta w,\qquad
  F=12\sum_i\big(B_i+d_i-(B_i-d_i)^2\big).                       \tag{5}
\]
The subtraction removes two counts per mark on each
triangle. Thus \(F\le24L_0\) where
\(L_0=\sum_i\min(B_i,d_i)\), by integrality.

For a triangle let \(z(w)\) count its corners with a marked
neighbor in that triangle. For \(w=0,1,2,3\) the values
are \(0,2,3,3\). Combining (3), the subtraction in (5)
and the marked edges internal to the triangle gives
\[
  u_5-6u_4+12w^2+(6b-42)w-12\binom w2
                         \ \le\ -66-12z(w).                     \tag{6}
\]
Indeed at \(b=1\), \(u_4=-6,\ u_5=-102\), giving equality.
For \(b\ge3\) the increase compared with \(b=1\) is at most
\[
          -27(b-1)-\tfrac94(b^2-1)+\tfrac32b^2+18(b-1)<0
\]
using \(k\le b\), \(\max(1,a_e)^2\ge1\) and \(w\le3\).

Put \(z=\sum_\Delta z(w)\) and let \(e\) count edges
outside the triangles whose two ends are marked. We get
\[
                  c_5-6c_4\le -66t-12z+24L_0-12e+R .             \tag{7}
\]
Here \(R\) is the remainder from \(C_*\) and its detours.
It is zero if \(s\ge6\), and 30 if \(s=5\). If \(s=4\)
and \(f\) edges of the square lie in triangles, then
\[
              R\le -84-3\sum_{e'\in C_*} a_{e'}+36W_4-6f .      \tag{8}
\]
There are at most \(f\) pentagons and each such edge
gives the triangle and square contribution of \(-36\).

### How many corners can see a mark?

Let \(T\) be the union of the triangles with just their
own vertices and edges. Let \(a\) be its number of
components and \(p\) the number of marks on its vertices.
Its cycle rank is \(t+\epsilon\) with \(\epsilon=0,1\).
Consequently
\[
     |V(T)|=2t+a-\epsilon,\qquad
      \sum_{i\in T}(B_i-1)=t-a+\epsilon .
\]
Contract each component of \(T\) to a vertex, retaining
loops and parallel edges. The resulting graph has cycle
rank \(1-\epsilon\).

Count incidences from a marked vertex along an edge
outside \(T\) to a vertex in \(T\). The number of
distinct edges used is at most \(a+t-p-\epsilon\).
Indeed they lie in the subgraph on the \(a\) contracted
vertices and \(t-p\) other marks, and any nonempty
subgraph on \(v\) vertices has at most \(v-\epsilon\)
edges. An edge counted twice must join two marked
vertices of \(T\), so there are at most \(e\) such edges,
and at most \(p\) by the same rank bound on the contracted
vertices containing marks. Thus there are at most
\(a+t-p-\epsilon+\min(e,p)\) incidences.

For the contribution from edges in \(T\), at vertex
\(i\in T\) at most one unit of \(\min(B_i,d_i)\) needs
to be counted before allowing \(B_i-1\) more units.
That first unit, when present from an internal edge, is
counted by \(z\). Adding the external incidences gives
\[
  L_0\le 3t,\qquad
  L_0\le z+2t-p+\min(e,p).                                       \tag{9}
\]
In particular combining (7) with these bounds separately,
then taking their average using \(\min(e,p)\le e\), gives
the two estimates
\[
\begin{split}
 c_5-6c_4&\le -6t-12|t-z|-12e+R,\\
 c_5-6c_4&\le -6t-12p+R.                                        \tag{10}
\end{split}
\]

When \(p\le1\) we have the stronger estimate
\(c_5-6c_4\le-18t+R\). In fact if \(W=\sum_\Delta w\),
then \(z=2W\). The number of internal incidences is \(2W\)
and there are no doubled external incidences. Since
\(W-p\le t-a+\epsilon\), we have
\(L_0\le2W+a+t-p-\epsilon\le2t+W\), as required.

### The short cycles

For \(s\ge6\) the first bound of (10) is strict against
zero. For \(s=5\) the second bound suffices if \(p\ge2\),
since then \(t\ge2\). For \(p\le1\) and \(t\ge2\) use
\(-18t+30<0\). For \(t=1\) a mark on the triangle gives
\(z=2,L_0=2\). A mark outside gives \(z=0,L_0\le1\).
Both give strict negativity in (7).

It remains to consider \(s=4\).

* For \(W_4\le2\) we have \(R\le-12\).
* For \(W_4=3\) we have \(t\ge3\) and \(e\ge\max(0,2-f)\).
  Thus \(R-12e\le12\), sufficient by (10).
* For \(W_4=4\) we have \(t\ge4,\ e\ge4-f\), so
  \(R-12e\le12+6f\). If \(f\le1\) this suffices.
  Otherwise each of the \(f\) different triangles has
  two or more marks. Thus \(6t+12|t-z|\ge6z\ge18f>12+6f\).

This proves (1).

## Examples needing degree five

For every \(k\ge1\) there is a diagram satisfying (1) with
\(2k\) triangles and
\[
                       V(e^h)=1-12k(k+8)h^5+O(h^6).
\]
Begin with a cycle of length \(r=4k+2\) on \(0,\ldots,r-1\).
At vertex zero attach \(2k\) triangles, each with two new
vertices \(u,v\) and a single outside label on \(uv\).
Mark one \(u\) on each of the first \(k\) triangles, and
mark cycle vertices \(3,7,\ldots,4k-1\). These are the only
marks. Take \(\chi_i=1\) on the marked cycle vertices and
zero elsewhere. The lengths
\(b_i=2\deg(i)+l_i+\chi_i-2-2r_i\) are all positive.

For a word, start with \(0,r-1\) and append \(i,i-1\)
for \(1\le i<r\). For each triangle replace the first
zero by \(u,v,0,z,u,v,z\) with new symbols, keeping
\(z\) as the outside crossing. Then perform the
[pair replacement](jones-sparse-cycles.md#examples-in-every-order-from-four-on).
To check the plane condition, give the cycle alternating
bits \(s_i\) starting with zero, and give every new \(u,v\)
bit one. Then \(s_i+s_j=1+a_{ij}\) modulo two on edges.
Use checkerboard bits \(s_i+\chi_i\) on the members of
\(H_i\), \(1+s_i\) on their negatives and zero on each
\(z\). Indeed common neighbor parity on a pair edge is
\(\chi_i+\chi_j+a_{ij}\), within a linked pair it is one,
and between a member and an incident negative or outside
crossing it is \(\chi_i\). Degrees and common counts on
nonedges are even. This verifies the plane test.

The derivatives \(v_2,v_3\) vanish by the two counts.
In degree four the triangles give \(-12k+12k=0\).
In degree five (3) gives \(-204k+96k\). The marked
vertices one step outside triangles give \(24k(2k-1)\),
cancelling \(-24\binom{2k}2\) from pairs of triangles.
The remaining term is \(-24\binom{k}2\) from two-edge
paths through zero, proving the formula.

## Checks and boundaries

The [series checker](../scripts/jones-many-triangles.py)
tests (2)–(4) by rational Taylor expansion and compares
the assembled coefficients with independent full binary
sums on fixed small forms. The [diagram checker](../scripts/jones-sparse-cycles.py)
applies the test to reduced connected summands.

~~~sh
python3 -S scripts/jones-many-triangles.py
python3 -S scripts/jones-sparse-cycles.py --self-test
~~~

[Lean](../Proofs/JonesManyTriangles.lean) checks the
arithmetic of (5)–(10) and the short-cycle inequalities.
The graph arguments and the expansion remain paper proofs.
The case \(\rho=t\) for several triangles, larger components
of \(J\), and triangles sharing edges are outside (1).
