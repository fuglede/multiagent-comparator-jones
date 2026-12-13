# A directed cycle test for Jones detection

Here is a class of knots on which arbitrarily high agreement with the
unknot at several roots of unity is forced by the construction. The
first possible difference at 1 can nevertheless be certified without
a bracket computation. The main point is a **noncancellation lemma
for a single cycle in any order along the knot**.

The [second test at minus one](jones-cycle-determinant.md) gives
strict positivity for many cycles together, and explains why all
the knots constructed here are ribbon.

## Diagrams

Take one or more layers of the following tangle of width \(W=2r+1\)
with \(r\ge1\). Number both faces from 1 to \(W\) in the same direction.
Start with the planar matching

* from input \(W\) to output 1,
* output arcs \(A_a=(2a,2a+1)\),
* input arcs \(B_b=(2b-1,2b)\).

Indices \(a,b\) range from 1 to \(r\). Mark on the input face the
short segments \(C_j=(2j,2j+1)\) where the output arcs of the preceding
layer will land. Stack the layers, then close cyclically without any
additional braiding. This gives the unknot. From the free output at
each seam we traverse \(B_1,A_1,B_2,A_2,\ldots,B_r,A_r\) before
running through the next layer.

In each layer choose an ordered list of operations \(e=(j,a,m_e)\).
Use any disk on the punctured boundary sphere that

* contains the marked segment \(C_j\) and output end \(2a\),
* contains no other punctures, and
* misses all other marked input segments and all the short output
  segments underlying \(A_b\) for \(b\ne a\).

Such a disk can follow a path from the segment to the output end.
The disk may wind and different disks may intersect. Act on the
boundary by \(m_e\ne0\) full twists on these three ends, positive
in the convention of a conjugate of \((\sigma_1\sigma_2)^3\).
Allow arbitrary signs and distinct choices for repeated pairs of
indices. Each twist is pure, so the resulting closure \(K\) is
still a knot.

Use a vertex \((i,j)\) at the seam **entering** layer \(i\), one
per marked segment. The operation above gives a directed edge
\[
                        (i,j)\longrightarrow(i+1,a)
\]
with indices cyclic in the number of layers. For one layer this
allows **any finite directed multigraph** on \(r\) ordered vertices.
Order the vertices cyclically along the knot, i.e. by layer, then
by increasing index.

## Result (paper proof)

If the graph is acyclic then \(K\) is unknotted. Otherwise let \(s\)
be its shortest directed cycle length, \(g=\gcd_e|m_e|\). Then
\[
     \left(\frac{t^{3g}-1}{1+t+t^2}\right)^s \mid V_K(t)-1
                             \quad\text{in }\mathbb Z[t^{\pm1}].     \tag{1}
\]
In particular for even powers the knot has determinant one and
agrees with the unknot through order \(s-1\) at **every** root
of \((t-1)(t^3+1)\).

For \(s\ge2\) there is a stronger statement. Combine parallel edges
for this coefficient only, giving them weight \(m_{uv}=\sum_{e:u\to v}m_e\).
Keep zero sums when determining \(s\). Then
\[
 [(t-1)^s](V_K-1)=
       \sum_{\gamma} W(\gamma)\prod_{uv\in\gamma}m_{uv},
              \qquad W(\gamma)\equiv 6\pmod {12},                  \tag{2}
\]
where the sum is over shortest directed cycles without base point
in the simple graph. The weight depends only on the two cyclic
orders on their vertices. Consequently:

* A **unique shortest cycle** with all its edge sums nonzero
  certifies \(V_K\ne1\) and exact order \(s\).
* More generally, discard zero products. If the smallest 2-adic
  valuation of a remaining product occurs an odd number of times,
  the coefficient has precisely that valuation plus one.
* With all edge sums odd, the test for an odd number of shortest
  cycles is just \([y^s]\det(I-yD)\ne0\) over the field of two
  elements, where \(D\) is the adjacency matrix. In the determinant
  expansion a nonempty collection of disjoint cycles of total length
  \(s\) must be a single cycle.

Length one gives zero at first order and is excluded from (2).
Cancellation **between** cycles is possible. There is no assertion
that a vanishing sum implies Jones one.

## Why a cycle is necessary

A marked input pair has opposite orientations. The
[mixed three-strand formula](jones-triple-twist.md#two-channels-and-two-evaluations)
gives the normalized twist operator
\[
      I+\Delta_e,\qquad \Delta_e=(t^{-3m_e}-1)P_e,
\]
where \(P_e\) is the transported projection on three through strands.
Use \(q=A^{-2},\ t=q^2,\ \delta=-q-q^{-1}\). In consecutive
positions the projection is
\[
 I+\frac{E_1E_2+E_2E_1-\delta(E_1+E_2)}{\delta^2-1}.
\]
It kills either adjacent cup by the diagram relations and has
through coefficient 1. Conjugation by the moving braid and inverse
is integral in \(q^{\pm1}\), and \(\delta^2-1=t^{-1}(1+t+t^2)\).
Thus each difference is divisible by the factor in (1). Closing
a term costs no denominator, since one closed circle is valued at
1. Divisibility in \(q\) descends to \(t\) by even and odd parts.

Expand the ordered products, selecting a subset of differences
and using identity elsewhere. Suppose a vertex is a source in
this subset but never a target. Its short output cap in the
preceding layer is untouched. Slide it through the seam onto its
marked input segment. Even for a single layer, the short output
cap has its own collar disjoint from all selected supports and
the two seam strands carry it to the input. Starting from the
outside, pass all disks disjoint from this segment. At the first
selected twist with this source, two of its three points are
already paired inside the disk. Its difference kills the term.
Indeed the projection kills the cap, also after changing coordinates
in the disk. Equivalently expand all the other differences into
signed choices of twists and identities and cancel the two choices
at this twist by isotopy. A full twist with a short return arc
slides off the remaining single strand, ignoring framing.

In an acyclic graph this isotopy removes the twists at a source
one by one, and induction removes all twists. In the expansion,
any nonempty surviving subset must contain a directed cycle by
following predecessors. This proves (1), and shows that at order
\(s\) only the edge sets of simple shortest cycles can contribute.

## Contracting one cycle

Put \(t=e^x\). By (1) the desired coefficient is unchanged on using
\(x^s\). A selected cycle of length \(s\) uses the linear term
of every difference and the remaining diagram at zero. Use the
[binary tensor at one](jones-annular-linking.md#the-two-dimensional-tensor-at-one)
and the three Pauli matrices \(\sigma_1,\sigma_2,\sigma_3\) there.
At zero each braid acts up to scalar by permuting tensor positions,
so conjugators only determine the three selected ends. The through
projection specializes to symmetrization. Indeed it kills the
antisymmetric part on either adjacent pair, and acts as identity
on the symmetric subspace. By the swap formula this is
\[
 P_e(1)=\tfrac16\left(3I+\sigma_b\cdot\sigma_c+
                   \sigma_d\cdot(\sigma_b+\sigma_c)\right),
\]
where \(b,c\) are the two source positions and \(d\) the target
position. Here \(\sigma_b\cdot\sigma_c=\sum_p\sigma_p^{b}\sigma_p^{c}\)
uses superscripts for tensor positions. For instance the sum of
the three transpositions divided by three is symmetrization
because alternation on three binary factors is zero.

Different edges of a simple cycle use disjoint boundary positions
in each layer. If an edge uses the part \(3I+\sigma_b\cdot\sigma_c\)
leaving its target untouched, the full projection at the next edge
kills that unchanged alternating pair. More explicitly the full
projection there kills a pair even after any operation symmetric
in its two positions that preserves the alternating line. **Both**
the displayed source-only part and the remaining coupling separately
kill an alternating source pair, by the alternating tensor identity
and \(\sigma_b\cdot\sigma_c=-3I\) on that line. Thus after expanding
every projection only the coupling survives.

The linear multiplier is \(-3m_e\). Turning the inputs of the
boundary tensor into a domain uses alternating duality, which
sends an insertion of a traceless matrix to right composition by
its negative. The surviving insertion therefore has multiplier
\(m_e/2\), with one \(\sigma_p\) at the target output and the sum
of the two \(\sigma_p\) insertions at the source inputs. Sum over
a color \(p\in\{1,2,3\}\) for each edge.

At a vertex let \(u\) be the incoming color, \(v\) the outgoing
one. Along the seam the leg \(2j\) is traversed backwards. With
the outgoing insertion on this leg one meets \(v\), then \(u\),
each with a minus sign from moving around a turn. In composition
order this gives \(\sigma_u\sigma_v\). With the outgoing insertion
on \(2j+1\), one meets \(u\) backwards and then \(v\) forwards,
giving \(-\sigma_v\sigma_u\). This is also obtained by the
[seam calculation](jones-annular-linking.md#the-seam-order-and-the-two-multipliers).
The sum is a commutator. The empty strand has normalized trace
one, so after removing the edge powers the result is
\[
 W(\gamma)=2^{-s-1}
      \sum_{\text{edge colors}}\operatorname{tr}
           \prod_{\text{vertices in reverse knot order}}
                     [\sigma_u,\sigma_v].                         \tag{3}
\]
The product includes just the vertices on the cycle. This proves
the coefficient formula, including independence from the disks
and hence the rule for parallel edges.

## The parity of (3)

Only proper colorings of the cycle survive, with distinct colors
at each vertex. Each commutator is then twice the ordered product.
In the resulting word every edge occurs twice. Move equal edge
labels together and cancel using the Pauli squares. Different
colors anticommute. Hence each proper coloring contributes exactly
\(1\) or \(-1\), with sign invariant under permuting the colors.
For an explicit sign, count pairs of edges of different colors
whose two occurrences alternate in the word. Each such pair
costs one minus sign. A nested pair costs zero or two.

For \(s\ge2\) every color orbit has six elements. There are
\(2^s+2(-1)^s\) proper colorings by taking the trace of the
\(s\)-th power of the three-by-three matrix with zero diagonal
and ones elsewhere (eigenvalues \(2,-1,-1\)). Thus there are
\[
                  \frac{2^{s-1}+(-1)^s}{3}
\]
orbits, an **odd** number. Their signed sum is odd regardless
of the knot order. This proves the congruence in (2). In the
special case of coincident cyclic orders,
\(W=2+(-2)^s\), by composing the commutator matrices in
[the linking calculation](jones-annular-linking.md#the-seam-order-and-the-two-multipliers).
In general even the magnitude can change.

[JonesCycleWeight.lean](../Proofs/JonesCycleWeight.lean) checks the
signed sum congruence for **any** list of alternating pairs, and
the odd-sum test after common factors are removed. It fixes the
first two colors by permutation symmetry. Given the first and
current colors, the parity of the signed sum of continuations is
one exactly when these colors differ, by induction on the number
of remaining edges. The input to the Lean theorem is the signed
coloring model. The geometric and tensor steps above are on paper.

## All cyclic repetitions

Use \(n\) identical layers. Suppose the base graph after merging
parallel edges has a unique simple directed cycle of length \(d\).
Set \(b=\gcd(d,n)\) and \(M=\prod m_{uv}\) around that cycle.
Assume \(M\ne0\). For **every** \(n\) with \(s=\operatorname{lcm}(d,n)>1\),
\[
 \operatorname{ord}_{t=1}(V_K-1)=s,\qquad
 v_2\big([(t-1)^s](V_K-1)\big)=1+v_2(b)+(n/b)v_2(M).
\]
In fact every closed walk in the base is a repetition of the
unique cycle, up to rotation. Each step in the lift also advances
the layer by one. The \(dn\) lifted vertices over that cycle thus
split into \(b\) cycles of length \(s\), each with product
\(M^{n/b}\). Rotating layers acts transitively on them preserving
knot order, so their weights are identical. Equation (2) gives
the claim. In particular with \(d>1\) and \(d\nmid n\), the first
difference can be strictly later than order \(n\), where the
[ordinary linking moment](jones-annular-linking.md) vanishes.

More generally if a length \(n\) closed walk exists in the base
and \(n>1\), the shortest lifted cycles have length \(n\) and
visit each layer once in order. With \(D_{uv}=m_{uv}\) (zero
for missing edges), the coefficient at order \(n\) is then
\((2+(-2)^n)\operatorname{tr}D^n\). Indeed starting at layer zero
counts each such lifted cycle just once.

## Small independent checks

The [script](../scripts/jones-annular-cycles.py) computes weights
by the sign rule, and separately computes full Laurent polynomials
using ordinary matching composition. In clockwise boundary order
it slides output end \(2a\) to just before the two marked input
ends, crossing intervening points all over or all under. It
twists the consecutive triple and undoes the slide. Other marked
segments pass as whole pairs. The phase per twist in these
coordinates is \(q^{-6}\).

~~~sh
python3 -S scripts/jones-annular-cycles.py --self-test
python3 -S scripts/jones-annular-cycles.py 0 3 4 1 2 5
~~~

The second command gives 54, compared with 66 for coincident
orders at length six. Here the arguments list the vertex labels
in knot order with edges going from each integer to its successor
modulo six. This occurs with three layers of the length-two cycle
\(1\to2\to1\). With respective exponents \(1,-1\) the direct
bracket gives first difference \(-54(t-1)^6\). The checks also
include one-layer examples, a pair of cycles interchanged by
rotation and the divisibility at the roots of \(t^3+1\) for
even exponents. The sign enumeration is for small examples only.
The oddness and all-period conclusions use no enumeration.
