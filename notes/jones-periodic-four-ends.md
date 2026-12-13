# Four moving ends and the four-strand Burau kernel

Number six boundary points clockwise from top left in a rectangle
with three at the top and three at the bottom. Start with the
matching
\[
                        M=(16)(23)(45).
\]
Move the first four ends by **any** \(g\in B_4\), then apply any
three-braids on the top and bottom triples separately. Denote the
annular closure by \(D\) and its cyclic lift by \(D_n\), as in the
[three-intersection theorem](jones-periodic-three.md). Write
\(p:B_4\to B_3\) for the fold taking \(\sigma_3\) to \(\sigma_1\)
and fixing the first two generators, and include \(B_3\) on the
first three ends. Set
\[
               h=p(g)^{-1}g,\qquad
               k=h\sigma_2 h^{-1}\sigma_2^{-1}.
\]

**Theorem (paper proof).** Suppose \(D_n\) is a knot of Jones
polynomial one for any \(n>1\). Then

* \(D_n\) is trivial **if and only if** \(k=1\) as a braid.
* If \(n=4\) or \(n\ge8\), then \(k\) has **identity generic reduced
  Burau matrix**.

Thus a counterexample at one of these latter periods would supply an explicit
nontrivial kernel element. Conversely, if the generic four-strand
Burau kernel were nontrivial, **one choice of \(g\) and of the
outside braids would give a counterexample for every \(n>1\)**.
In particular detection on this class at any single one of the
stated periods is equivalent to four-strand Burau faithfulness.
The equivalence uses no faithfulness hypothesis. The claim of
[Bharathram, Birman and Brendle, v2](https://arxiv.org/abs/2607.05283v2)
would imply detection in this family. The
[side word theorem](jones-periodic-side-words.md) gives a separate
unconditional detection result.

## Both representations in one tangle

Use the [five matching coordinates](jones-periodic-three-determinant.md#a-doubled-tangle-and-its-colorings)
\(x=(a,X)\), with \(X_{ij}\) the matching with top arc starting
at position \(i\), bottom arc starting at position \(j\), counting
positions from left to right on both rows. Write \(m_{ij}\) for
these matchings, so \(M=m_{22}\). The remaining matching \(I\)
has three straight through arcs. The two-dimensional matrix of a
tangle is
\[
     B=a I_2+XG,\qquad G=\begin{pmatrix}\delta&1\\1&\delta\end{pmatrix},
                       \quad \delta=-q-q^{-1},\quad q=A^{-2}.
\]
Remove overall bracket phases. The boundary action is by \(I+qE_i\)
on positive crossings.

The span \(U\) of \(m_{11},m_{21}\) is invariant under the first
four ends. The action on it is the two-dimensional fold \(F(g)\).
The quotient with ordered basis
\[
                         m_{12},\ m_{22},\ I
\]
is the three-dimensional Burau action \(C(g)\). Indeed on \(U\)
the first and third caps act alike. On the quotient each \(E_i\)
has just row \(i\) nonzero, with \(\delta\) in position \(i\)
and 1 in neighboring positions. This gives
[the Burau convention](jones-powers-blocks.md#the-cycle-traces-at-1)
before diagonal change of basis. The same row rule holds in
dimension two for the fold. The fifth cap \(E_5\) commutes with
this \(B_4\) and takes \(M\) to \(m_{21}\).

By [three-intersection rigidity](jones-periodic-three.md) the two
conditions \(a=0,\ \det B=0\) hold after the outside braids.
They therefore hold on \(x=gM\) itself, since multiplication on
either side by three-braids is invertible in each block. Hence
\(\det X=0\). Reading the quotient and applying \(E_5\) give
\[
       C(g)e_2=(X_{12},X_{22},0)^{\mathsf T},\qquad
       F(g)e_2=\delta X_{\cdot 1}+X_{\cdot 2}.                      \tag{1}
\]
Both vectors are nonzero and the two columns of \(X\) are
dependent. Consequently the three-dimensional vector is
proportional to the two-dimensional one embedded in the first
two positions. Here it is important to use **both** blocks.
A unit vector in the first two positions alone need not come
with a braid in \(B_3\) realizing its line.

Since \(C(p(g))\) acts by \(F(g)\) on that plane, \(C(h)\)
preserves the \(e_2\) line. The middle generator is a reflection
with one exceptional eigenvalue on this line and the identity
on its orthogonal complement in the
[Burau form](four-strand-burau-lattice.md), with the corresponding
basis change. The form is nonsingular generically and the line
has nonzero norm. Thus \(C(h)\) commutes with \(C(\sigma_2)\),
so \(C(k)=I_3\).

## When a core forces a disk at the top

Regard the cut tangle as three arcs in a ball. A cap disk on a
triple of ends will mean a disk **disjoint from the strings**,
properly embedded in the ball, whose boundary in the triple
face surrounds two of those ends. A *trivial three-string system*
means three simultaneously boundary-parallel arcs, with the
positions of the endpoints free under homeomorphism of the ball.
The tangle here is such a system, since moving the boundary of
a crossingless matching by a braid extends over the ball.

Suppose \(D_n\) is trivial. By the
[periodic disk argument](jones-periodic-traces.md#repeated-tangles-and-annular-jones-detection)
\(D\) is isotopic to the core of the solid torus. Thus its exterior
in the solid torus is \(T^2\times I\). The radial cut with three
small holes excised is a disk with three punctures and has
nonabelian free fundamental group. It cannot inject into this
exterior's fundamental group. In the cut exterior at least one of
the two copies of the cut therefore fails to inject. Otherwise
gluing the copies gives an HNN extension with injective edge
maps and the cut group injects by the normal form theorem.
By the [Loop Theorem for a boundary subsurface, Theorem 1.3.1](https://www.maths.gla.ac.uk/~mpowell/Aschenbrenner-Friedl-Wilton-3-manifold-groups-final-version-031115.pdf#page=13)
there is a compression disk on one copy. Its boundary surrounds
a nonempty even number of endpoints, since it separates the ball
and is disjoint from the strings. This gives a cap disk on the
top or bottom triple.

In fact there must be a cap disk on the **top** triple. If
we first obtain a bottom disk, remove the ball it cuts off
with its one arc. The other ball is a rational two-string
tangle. Indeed forgetting the separated arc in the original
system leaves two simultaneously trivial arcs, and removing
the resulting empty ball along one disk does not change this
pair up to homeomorphism. The rational tangle has a separating
disk for its two arcs. Its boundary can be put in the top
triple face, since the complementary disk of the boundary
sphere has just one marked end and can be shrunk to a small
neighborhood of it by isotopy. Push the separating disk off
the interface to get the required top cap disk. Undoing the
outside braids preserves the existence of this disk.

## A unique disk boundary on the first four ends

Let \(U_4\) be the disk containing the first four ends on the
boundary of the ball, with the top triple face inside it.
For \(M\), the only isotopy class of essential disk boundary
in \(U_4\) disjointly compressing the tangle is the curve \(C_0\)
around the arc from 2 to 3. Here and below isotopies of curves
avoid the marked points. To see the uniqueness, note first that
the enclosed set must be \(\{2,3\}\), since ends 1 and 4 join
the two outside ends.

Take the standard cap disk with boundary \(C_0\) and a second
such disk with boundary \(C\). Minimize boundary intersections
in \(U_4\) and remove intersection circles of the disks by
innermost disk surgery. This surgery preserves the second boundary
and misses the strings. If intersections remain, an outermost
arc on the second disk cuts off a subdisk with the other boundary
arc in \(U_4\) ending on \(C_0\). Within the ball on its side of
the standard disk this subdisk separates.

* On the cap side, the boundary arc cannot separate 2 from 3
  since those ends are joined in that ball. It therefore cuts
  off an empty disk against \(C_0\).
* On the other side, choose the disk cut off against \(C_0\)
  that does not contain the outside boundary of \(U_4\).
  It cannot contain 1 or 4, since these join outside ends in
  that ball. So it too is empty of marked points.

In both cases an innermost bigon contradicts boundary minimality.
With disjoint boundaries enclosing the same two points the curves
are isotopic, proving uniqueness. Applying \(g\) gives the unique
class \(g C_0\) for \(gM\). Thus the top cap disk implies \(g C_0\)
has a representative entirely in the top triple.

A three-braid \(s\) now takes \(C_0\) to \(g C_0\) by placing the
two-puncture disk in the top triple. Then \(s^{-1}g\) centralizes
\(\sigma_2\) since the positive half twist on a given two-puncture
disk is unique. Its fold \(s^{-1}p(g)\) also centralizes \(\sigma_2\).
Their quotient \(h\) therefore centralizes \(\sigma_2\), so \(k=1\).
This argument works at every period greater than one.

Conversely if \(k=1\), \(h\) preserves the two-puncture disk
\(C_0\) by squaring the commuting half twist and using uniqueness
of the curve of a Dehn twist. Equivalently use the
[arc stabilizer description](four-strand-one-pair.md#the-disk-stabilizer).
Thus \(g C_0=p(g)C_0\) is in the top triple and a top cap disk
exists. Its separated arc is trivial and the other two arcs form
a rational tangle. For the first assertion the separated arc is
a boundary-parallel string of the original system. A bridge disk
can be cut down to the cap ball: first isotope its boundary arc
into the cap face ignoring the other strings, then remove
intersection circles with the cap disk. For the second assertion
forget the arc as above. Make the cap standard by a top boundary
braid. The remaining rational tangle, with three bottom ends
and one other end, is obtained by braiding the bottom triple
on an elementary matching. Indeed in a
homeomorphism taking the elementary two-string system to this
one, arrange that the distinguished fourth endpoint is fixed
using symmetries of the elementary system. A boundary map fixing
one point is represented by a braid on the other three.

We have thus reduced to one through arc with rational sides.
As in the [side argument](jones-periodic-rational-side.md#starting-with-one-through-strand)
the closure is a rational knot and its cyclic lift is a connected
sum of copies of that knot. Under the assumed unit Jones condition
it is trivial. This proves the equivalence with \(k=1\).

## If the generic kernel is nontrivial

Choose \(g\ne1\) in the kernel with \([g,\sigma_2]\ne1\).
Such a choice is possible by conjugating a nonidentity kernel
element, since all the generators are conjugate and the kernel
meets the center trivially by the full twist matrix.
By the [folding calculation](four-strand-half-twist-fold.md#converse-at-the-group-level)
\(g\) is pure, has writhe zero, and \(p(g)=1\). Its action on
the five-dimensional matching space is the identity with the
crossing phase removed. Indeed it is the identity on the quotient
and on \(U\), and \(\delta^{-1}E_5\) is an equivariant projection
onto \(U\) over the fraction field. Thus the representation splits.

Choose a final top three-braid moving the cap \(23\) to \(12\)
in the elementary matching, for instance
\((\sigma_1\sigma_2)^{-1}\). With no insertion this gives
\(m_{12}\) up to framing. Purity ensures the same endpoint
pairing after insertion, so every lift is a knot of winding one.
The bracket vector remains a signed monomial times \(m_{12}\).
This matching has scalar zero and rank-one matrix of trace one.
Thus every lift has monomial Jones polynomial, necessarily one
by the [value and derivative at one](jones-first-order-at-one.md).

On the other hand \(h=g\), so \(k\ne1\). The implication from
a trivial lift to \(k=1\) above used only \(n>1\) in the topology.
Hence **every** lift of period greater than one is nontrivial,
proving the converse.

## Checking a word

The [checker](../scripts/jones-periodic-three.py) reads boundary
twists in execution order. With the above final braid alone, run

~~~sh
python3 -S scripts/jones-periodic-three.py --start 22 -1 -2
python3 -S scripts/jones-periodic-three.py --self-test
~~~

For the first command the commutator has empty reduced word in
the [free kernel of the fold](four-strand-outer-transfers.md)
and every proper lift is trivial. The checker can drop any
final braids on the separate triples when testing for a disk.
The self-test compares (1) with the two Burau matrices on fixed
examples and checks the elementary rotations from the matching
\(M\). These checks concern conventions and sample identities.
They do not test faithfulness.
