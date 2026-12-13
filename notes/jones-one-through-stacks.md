# A topological nontriviality test for stacks of tangles

Take odd \(w\ge3\). A layer is a \(w\)-string tangle in
\(D^2\times[0,1]\) with \(w\) points at each end and no closed
components. A face is one of the two end disks with its marked
points removed. Call a face incompressible if no essential simple
closed curve in it bounds a disk in the ball disjoint from the
strings. Use embedded disks throughout. The condition makes sense
even for knotted strings.

**Theorem (paper proof).** Stack at least eight layers, each
with exactly one string joining its two faces, both faces
incompressible. Close cyclically with any braids in the gaps.
If the result is a knot, it is nontrivial.

There is no periodicity assumption. Neither the tangles nor the
braids have to agree. One can absorb each gap braid into a face
of the next layer by a boundary homeomorphism. This preserves
the hypotheses. The number eight comes from four layers on each
side of a sphere. We do not assert sharpness.

## Bracket tests for the hypotheses

The ordinary coefficient of the diagram with all \(w\) strings
straight through, if nonzero, suffices for incompressibility of
both faces. Indeed a compressing disk cuts off a nonempty collection
of complete strings ending in that face. Put their ends first
by a braid on the face. The portion cut off then supplies only
pairings on those ends. Its bracket expansion cannot contribute
to the all-through diagram. The change of coordinates acts
invertibly on the one-dimensional through quotient.

For \(w=3\) one can instead require nonzero determinant of the
[two-dimensional block](jones-periodic-three-determinant.md#a-doubled-tangle-and-its-colorings).
A compression would cut off exactly one string. In coordinates
placing the two ends next to each other, even a knotted string
in that ball has bracket proportional to a cap. Thus the image
of the block, or the image after turning the tangle upside down,
has rank at most one. These rank tests use the generic bracket.
They do not require knowing the Jones polynomial of the closure.

## Two layers obstruct a disk across the stack

Use the side annulus \(\partial D^2\times[0,1]\). A rectangle
across a stack means a disk disjoint from the strings, whose
boundary consists of an essential arc in each face with both
ends on its outer circle, and two spanning arcs in the side
annulus. An essential arc here has marked points on both sides.
Straighten the two side arcs so each meets every intervening
seam circle exactly once. Winding in the annulus is allowed.

In disk arguments below, circular intersections with the interior
seam disks can be removed. Minimize their number. An innermost
one on the test disk bounds a disk lying in a single layer,
so is inessential on the seam by the face hypothesis. Among
circles inside the resulting unpunctured disk on the seam take
one innermost there. Its subdisk on the seam is disjoint from
the rest of the test disk in its interior, since intersection
arcs have endpoints on the seam boundary. Replace the subdisk
of the test disk by a slightly pushed copy of this seam disk.
This decreases the count and does not change the outer boundary.
In particular the two exterior faces of **any** consecutive
stack are incompressible, by applying this argument to a proposed
compression with boundary on one exterior face.

There is no rectangle across two consecutive layers. After the
circle removal the middle seam meets the rectangle in one arc.
Every point on the seam belongs to the **same string** of this
two-layer stack. To see it, the two outside faces already have
\((w-1)/2\) complete strings each in their own layers. The two
remaining outside endpoints must be joined, and any unused seam
point would be on a closed component, impossible in the final knot.

The rectangle separates the ball and misses the strings, so all
seam points lie on the same side of its intersection arc.
Consequently the arc cuts off an unpunctured disk on the seam.
Join this disk to the portion of the rectangle in the first
layer. Its boundary consists of the essential arc in the first
face and an arc going around the side. In the boundary of this
layer the latter arc can be moved into the outer collar of
that face, because it runs in the side annulus with both ends
on the same boundary circle. This gives a compression, impossible
since both sides of the face arc have marked points.

The same argument rules out rectangles across **any stack of
length at least two**. Alternatively cut such a rectangle at
all seam disks. Each intersection arc is essential by applying
the preceding capping argument to the prefix ending there,
whose exterior face is incompressible. The first two layers
would then contain a rectangle.

## Four layers have incompressible punctured boundary

Split the stack at a middle seam with at least two layers on
each side. Suppose a disk compresses the entire punctured
boundary sphere. Minimize its boundary intersections with the
seam circle by isotopy avoiding punctures. Remove internal
intersection circles as above. If the boundary misses the
seam circle it lies in an incompressible exterior face, after
moving it off the side collar. This is impossible.

Otherwise take an outermost intersection arc on the disk.
The subdisk it cuts off lies on just one side of the seam.
Its boundary arc on the punctured sphere is essential in that
side's exterior disk by minimality, since a boundary-parallel
arc would give an empty bigon after taking an innermost such
arc. Its arc on the seam disk must also be essential. Otherwise
capping with an unpunctured seam disk would give a compression
at the exterior face as before. Pushing along collars now
exhibits a rectangle across at least two layers, a contradiction.

## Closing the stack

Put a sphere around four consecutive layers, leaving at least
four outside. Both punctured boundary spheres are incompressible.
Indeed the outside is the remaining stack in a ball, up to a
collar on the side annulus. This description uses a standard
unknotted solid torus for cyclic closure. A complementary angular
sector is a ball. Its side annulus runs longitudinally in the
exterior solid torus, since its core is a meridian of the original
torus. In product coordinates on the exterior this annulus is
a circle times an interval in the boundary of the disk, so the
exterior just adds a collar. Equivalently
realize the two stacks as tangles in opposite balls glued along
their punctured end disks and the intervening annulus.

If the knot were an unknot, intersect a spanning disk with the
sphere. Circular intersections can be removed by the same
innermost argument using incompressibility on both sides.
An outermost arc now cuts off a disk parallelizing an arc of
the knot to the sphere. The frontier of a small neighborhood
of this disk and knot arc on its side gives a compressing
disk on the sphere enclosing exactly the two endpoints. It is
essential since the sphere meets the knot in \(2w\ge6\) points.
This proves the theorem.

In particular, for a zero-through three-string tangle with
nonzero two-dimensional determinant, **every** connected braid
completion at \(n\ge8\) in the
[power test](jones-zero-through-powers.md) is nontrivial.
This supplies a direct disk proof in that range, with no
exceptional central power.
