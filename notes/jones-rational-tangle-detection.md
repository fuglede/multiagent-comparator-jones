# From tangle brackets to knots, in any number of strings

A rational \(m\)-string tangle here means \(m\) simultaneously
boundary-parallel strings in a ball, equivalently a boundary
homeomorphism applied to an elementary matching. When comparing
tangles take unframed isotopy relative to the marked boundary.
Let \([T]\) be the Kauffman bracket vector in the crossingless
matching basis, with a deleted circle worth \(-A^2-A^{-2}\).
Write \(\doteq\) for equality up to a unit of
\(\mathbb Z[A^{\pm1}]\), i.e. a signed monomial.

**Theorem (paper proof).** For every \(m\ge2\) the following
assertions are equivalent.

1. The Jones polynomial detects the unknot.
2. For every rational \(m\)-string tangle \(R\) and every tangle
   \(T\) on the same boundary, \([T]\doteq[R]\) implies \(T=R\).

In fact fix **one** rational target \(R\) and **one** period
\(n>1\). There is a list of \(m(m-1)\) closures depending only
on \(R,n\). If \([T]\doteq[R]\), all the closures of \(T\)
are knots with Jones polynomial one. They are **all unknots
if and only if \(T=R\)**. Each has rotational period \(n\)
with absolute linking number one with the axis. The construction
uses \(m\) intersections with a radial cut for odd \(m\), and
\(m+1\) for even \(m\).

Thus even one prescribed proper period suffices to convert a
failure of tangle detection into a failure of knot detection.
For two rational tangles one can weaken the premise to
**projective equality** over \(\mathbb Q(A)\), because each
bracket vector has coefficients generating the unit ideal.
Indeed the boundary action and its inverse are integral Laurent
matrices, and the initial matching is a basis element. For an
arbitrary second tangle the unit requirement matters, as tying
a local knot multiplies the whole vector by a scalar.

The two-string case has a different proof by two ordinary
fillings in [Sikora, §9](https://arxiv.org/abs/2005.08162).
For rational tangles on three strings there is also a
[single-closure test](jones-periodic-face-rank.md#a-single-closure-for-the-projective-bracket).

## The closures

Apply a common boundary homeomorphism reducing \(R\) to \(M\),
with pairs \(1,\ldots,m\) drawn as disjoint short arcs joining
successive points on the equator. Such a move extends over the
ball and acts projectively and invertibly on the bracket.
Continue writing \(T\) for the other tangle.

First \(T\) has no closed components and has the pairing of \(M\).
To see this, close against a complementary matching making \(M\)
a single circle. At \(A=1\) the absolute value of the closed
bracket with one circle worth one is \(2^{s-1}\), where \(s\)
is the number of components, by crossing changes. Thus \(T\)
also closes to a knot and has no closed components. Closing
instead against \(M\) itself gives \(m\) components, which
forces exactly the same pairs.

Take a basepoint off the equator and meridian paths in the
northern hemisphere fanning out to the endpoints. Choose a first
end on each arc, in equatorial order. For each ordered choice
\(i\ne j\) make a top disk by taking a neighborhood of the
following paths and ends, together with the basepoint.

* Take both ends of \(i\) and neither end of \(j\).
* Take the first end on every other arc.

Include the short bridge arc at \(i\) in the disk by filling the
empty sector between its two paths. This adds no punctures. Its
two meridians have product conjugate to the loop around that
standard bridge. The complementary bottom disk contains the
bridge at \(j\). The other \(m-2\) bridge arcs cross the disk
boundary once each. If \(m\) is even add a separate elementary
string from top to bottom along an unused interval of this
boundary, disjoint from the rest. Equivalently join a small
one-string ball along an empty patch straddling this interval.
Put \(w=m\) or \(m+1\) accordingly. The two disks have \(w\)
ends each and \(w\ge3\) is odd.

Identify the disks with the end faces of a cylinder so that
\(M\), including the extra string when used, becomes the
crossingless diagram
\[
  \text{top cap }(1,2),\qquad \text{bottom cap }(w-1,w),
  \qquad k\text{ at top joins }k-2\text{ at bottom }(3\le k\le w).
\]
Indeed on each disk the ends other than the cap have disjoint
paths to the common boundary. Match these paths in order on
both faces, placing the isolated cap on the desired side.
The paths terminate at interior marked points, so they do not
separate the disk and obstruct moving the cap. Use the same
boundary maps on \(T\).

Close in an annulus and take the cyclic lift of degree \(n\).
The base closure of this diagram of \(M\) is a single embedded
circle. The odd positions form one chain, the even positions
another, and the caps join them at both ends. The circle is
essential by odd intersection, so the base is a core and its
lift an unknot. For \(T\) the identical pairing gives the
same connectedness and winding up to sign. The bracket of the
lift is a monomial since each copy can be replaced skein
theoretically by the diagram of \(M\), up to a unit. Thus
Jones is one by the [value and derivative at one](jones-first-order-at-one.md).

## The obstruction at the cut

If both punctured faces inject on fundamental groups into the
cut tangle exterior, the lifted knot cannot be trivial. Gluing
gives an HNN extension containing the free face group of rank
\(w\), whereas the exterior of a core in the solid torus has
abelian fundamental group. A trivial proper lift would force
a core by the [periodic disk argument](jones-periodic-traces.md#repeated-tangles-and-annular-jones-detection).

By the [Loop Theorem for a boundary subsurface](jones-periodic-four-ends.md#when-a-core-forces-a-disk-at-the-top),
failure of injection at the top gives a properly embedded disk
disjoint from the strings, with boundary enclosing a nonempty
set of top ends. These ends must be paired among themselves
because the disk separates the ball. Thus it separates **just
string \(i\)** from all other strings. At the bottom the same
conclusion holds with \(j\). The extra string does not affect
either implication. After forgetting it one can absorb the empty
ball along its attaching disk.

Split \(T\) by disks disjoint from the strings, with boundaries
anywhere on the punctured sphere, until no piece admits a further
split into two nonempty systems. At each step isotope the new
disk boundary off the old disk faces, which are unmarked disks
on the boundary sphere of the current piece. All pieces are balls. If a
piece has at least two strings, choose \(i,j\) from this piece.
Neither can be separated individually in \(T\), since forgetting
every other piece gives back that piece up to homeomorphism,
and a separating disk for one string would still separate it
from the others in the piece. Hence both faces inject for this
choice. This disposes of **all** cases with such a piece.

The remaining case is a system split into one-string balls.
Replace each string in its ball by an unknotted arc to get a
rational tangle \(S\). In fact each small ball meets the original
sphere in a connected planar region with the two ends of its arc
(the regions are obtained by cutting the sphere along disjoint
circles). Choose an embedded bridge in each region. The original
system is \(S\) with local knots tied in these arcs, since any
one-string tangle is a long knot. If \(S=M\), a nontrivial
local knot makes every lifted knot nontrivial by connected sum.
In this case all lifts are trivial only if \(T=M\).

It remains to show that when \(S\ne M\) some closure of \(S\)
has both face injections. That lifted knot remains nontrivial
after tying any local knots. The argument for \(S\) uses only
its pairing and rationality, with **no assumption on its bracket**.

## Selecting a face by free rank

The exterior group of \(S\) is \(F_m\), with the meridians of
its strings giving the standard basis up to choices of paths
and orientations. Thus a system of based meridians maps in
abelianization to the signed basis elements of the corresponding
strings. We use that a tuple of length \(d\) generating a
subgroup of free rank \(d\) is a free basis, by
[Hopficity](jones-periodic-face-rank.md#determining-triviality-at-all-periods).

For some \(i\) the standard bridge loop of \(M\) is nontrivial
in this group. Otherwise each loop bounds a disk avoiding \(S\)
by [Dehn's lemma, Corollary 3.2](https://pi.math.cornell.edu/~hatcher/3M/3M.pdf#page=49).
Use small disjoint boundaries and remove disk intersections by
innermost circle surgery. This isolates each string against its
prescribed bridge. Each isolated string is unknotted there,
since on forgetting the others it is a trivial arc in the ball
and removing empty balls along disks preserves this property.
This would give \(S=M\).

Write \(u,v\) for the corresponding first and second meridians
of \(i\) based along our paths. Since \(uv\ne1\) and their
abelianizations are opposite primitive vectors, they cannot
lie in a cyclic subgroup. Thus they freely generate rank two.
Let \(x_l\) be the chosen first meridian of each other string.
The group generated by \(u,v\) and all \(m-1\) elements \(x_l\)
has rank at least \(m\), by abelianization.

**Deletion lemma.** One can omit a single \(x_j\) so that the
remaining \(m\) elements are free. To see it, append the \(x_l\)
in any order until the tuple first fails to be free. If it never
fails, omit any one. Otherwise, when \(x_j\) is appended to
a free tuple of length \(d\), the subgroup now has rank at most
\(d\), and at least \(d\) by abelianization. Replace these
\(d+1\) generators by a basis of \(d\) elements. This basis
together with all the unprocessed \(x_l\) generates the original
group by \(m\) elements and is therefore a free basis. So the
unprocessed generators are free over the whole subgroup at the
failure step, in particular over the previous free tuple. This
proves the deletion assertion.

For each such deletion the top group injects. If an extra
string is added, its meridian adds a free factor on both the
top face and the exterior, by gluing along a disk.

## Ensuring injection on the opposite face

If the bottom fails to inject for \(j\), a disk isolates \(j\)
away from the entire original top face. Forget any extra string.
Splitting the exterior along this disk gives a **free factor**
\(K_j\le F_m\) containing \(u,v\) and every \(x_l\) except
\(x_j\), based at the common northern basepoint. Its rank is
\(m-1\) since the remaining system is rational by forgetting
one string. Its image in abelianization is the coordinate
hyperplane missing \(j\). A subgroup of \(K_j\) can have rank
\(m\), so the free factor assertion is important.

* If the original tuple has rank \(m\), use the deletion given
  by the lemma. A basis of \(K_j\) and \(x_j\) would be free
  by independence in abelianization. Thus adjoining \(x_j\) to
  the retained free tuple in \(K_j\) would give rank \(m+1\),
  a contradiction.
* If it has rank \(m+1\), every deletion works at the top.
  Were every bottom to fail, \(\bigcap_{j\ne i}K_j\) would be
  a free factor containing \(u,v\). Its image in abelianization
  lies in the single coordinate \(i\), impossible since a free
  factor injects on abelianization and this one has rank at
  least two.

For the intersection fact, choose a rose basis displaying a
free factor \(K\) as a subrose. In the covering graph for a
subgroup \(L\), the base component over this subrose carries
\(L\cap K\). It is a free factor of \(L\), by extending a
spanning tree of the component. Iterate, using transitivity of
free factors. This also follows from the
[Stallings graph description](https://arxiv.org/abs/math/0202285).

We have obtained both injections for at least one pair. This
proves the closure test and the implication from knot detection
to tangle detection. For the reverse implication tie a knot of
Jones polynomial one locally into one string of \(M\). It
changes the bracket by a unit. Relative isotopy back to \(M\)
would make the knot trivial, as seen by closing against a
complementary matching giving one circle. This completes the proof.
