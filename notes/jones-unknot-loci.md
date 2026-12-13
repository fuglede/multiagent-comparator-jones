# Deciding Jones detection in a whole twist family

**Theorem (paper proof).** Start with a knot and an unlink of
circles in its complement bounding disjoint disks in the ambient
three-sphere. Twist along these disks, allowing any number of
strands of either orientation. Let the signed numbers of full
twists be arbitrary integral affine functions of
\(u\in\mathbb Z^b\). Then
\[
  \{u:\ K_u\text{ is the unknot}\}
       =\bigcup_{j=1}^N (P_j\cap\mathbb Z^b)                    \tag{1}
\]
for a **computable finite list of rational affine subspaces**
\(P_j\subseteq\mathbb Q^b\). There are no additional congruence
conditions inside the subspaces. In particular on any affine
line, either all knots are unknots or only finitely many are.

The [Jones-one locus](jones-twist-loci.md) has precisely the
same type of description, for a different reason. Thus it is
decidable whether **any** of the parameters give a counterexample
to Jones detection. More generally the same applies with the
Jones polynomial constrained to any fixed target. Below we
deduce a decision procedure for the class of **all knots of
canonical genus at most a given integer**.

This is an algorithm in principle. It involves 3-manifold
decomposition and can have very large finite branching.
No search over a presumed range of twist lengths, or bound
on canonical genus for the general detection problem, is used.

For algebraically split twisting circles the [parallel circle
theorem](jones-parallel-circles.md) gives a stronger description
of maximal families and a polynomial counterexample criterion.

## Arithmetic of slopes

[Lean](../Proofs/JonesUnknotLoci.lean) checks the shear
merge, the internal factor of the product coefficient, the
section relation in (3) and preservation of primitivity.

Use primitive integer columns up to sign for slopes on a torus
with a chosen basis. We allow a column of the form
\[
    C_0 T^{a_1(u)} C_1\cdots T^{a_l(u)} C_l v,
    \qquad T^a=I+aN,\quad N=\begin{pmatrix}0&0\\1&0\end{pmatrix}, \tag{2}
\]
with \(C_i\in GL_2(\mathbb Z)\), \(v\) fixed primitive and
the \(a_i\) integral affine. This includes the original
meridian plus an integral affine multiple of the disk longitude.
It is preserved by fixed changes of basis and by twisting a
variable slope by another affine number of twists.

**Lemma.** For any fixed nonzero row \(w\) and fixed integer
\(h\), the parameters with \(w\) times (2) equal to \(h\) have
an effective description as in (1). If this coordinate is
identically \(1\) or \(-1\), the entire column is affine.
The assertions also hold after restricting to the integer
points of any rational affine space.

To prove this, use integer coordinates on the restricted
lattice (or discard if empty). Absorb constant powers. If
\(NC_iN=0\) at an internal matrix, its upper right entry is
zero and its diagonal entries are units. Conjugation by it
takes a shear to the same or the opposite shear, so the two
powers merge with a signed sum of exponents. Also drop a
rightmost shear if \(NC_l v=0\). Iterate these reductions.

If \(w C_0 N=0\), the first shear is invisible to the row.
Remove it for the scalar calculation. If a second shear
exists, the row then sees it, since \(NC_1N\ne0\).
With \(s\) visible shears the scalar is a multi-affine
polynomial in their formal exponents, with **nonzero integer
coefficient** of their product. Indeed that coefficient comes
from choosing \(N\) at each shear, and \(N\) has rank one.
Thus after substitution it has total degree \(s\) in the
parameters, since each remaining affine form has nonzero
linear part. This proves the assertion about an identically
unit coordinate, since at most one invisible shear can remain.

When \(s>0\), subtract \(h\) and let \(B\) be the sum of
the absolute values of all coefficients other than that of
the full product, in the formal variables. If every visible
exponent has absolute value greater than \(B\), the top
term strictly dominates the rest. Branch on one visible
exponent taking one value in \([-B,B]\). Each branch imposes
a genuine affine equation. Recurse in lower dimension, with
constant coordinates decided directly. This proves the lemma.

In particular a prescribed slope is tested by a determinant
equal to zero. Distance one from a given slope is a determinant
equal to \(1\) or \(-1\). If the distance is constantly one
then one of the two signs holds identically, by the polynomial
identity principle on the integer lattice.

## Topological reduction

Drill the twisting circles, retaining the distinguished knot
torus \(T_*\) as an unfilled boundary. The other boundary
tori have slopes (2). For every parameter the filled manifold
is a knot exterior in \(S^3\), since the twists have this
surgery description. An exterior is a solid torus exactly
for the unknot. For instance the bounding disk of a solid
torus meets the peripheral torus in the preferred longitude,
by homology, and can be extended to a spanning disk.

We keep the following invariant throughout. The unfilled
compact manifold, after the prescribed fillings at \(u\),
gives this same exterior with its distinguished boundary.
In particular the unfilled manifold embeds in \(S^3\).
Whenever a slope is constant, fill it now and restart.
Split along essential separating spheres and cap, keeping
only the summand containing \(T_*\). Indeed every sphere
separates in \(S^3\), and in each filled knot exterior it
bounds a ball on the side away from \(T_*\). This proves
the invariant for the retained summand. A solid torus with
only \(T_*\) gives the whole remaining parameter space.

Take a decomposition of the irreducible manifold along
incompressible tori into Seifert pieces and finite-volume
hyperbolic pieces. Existence follows from JSJ decomposition
and geometrization, as recalled in
[Lackenby, §4](https://link.springer.com/article/10.1007/s00208-018-1757-x).
The decomposition graph is a tree because every torus separates
in \(S^3\). A Seifert piece here has planar orientable base.
An orientation-reversing simple loop in the regular base
would give a closed embedded Klein bottle, impossible in
\(S^3\). A nonseparating loop in a positive-genus orientable
base would give a nonseparating torus. Thus we can present
each Seifert piece by a planar surface times a circle, with
some tori already assigned constant slopes of multiplicity
at least two for exceptional fibers. This uses triviality
of an oriented circle bundle over a surface with boundary.

In any piece call the tori to adjacent pieces and \(T_*\)
(if present) its **retained boundaries**. Every piece has
at least one. All other boundary tori are to be filled.
We first describe an exact simplification that can apply to
an entire parameter space at once.

### Passing a slope across a Seifert piece

Assume a Seifert piece has just one retained boundary. Use
coordinates \(b_i,f\) where \(b_i\) is the oriented section
boundary of a product presentation and \(f\) the circle
fiber. Include the exceptional fibers in the list of fillings.
Suppose all but at most one slope have distance identically
one from \(f\). Normalize those columns to
\(b_i+q_i(u)f\). The lemma makes each \(q_i\) affine.

The result is a solid torus for **every** parameter.
If a last slope \(p b_j+q f\) remains, the meridian on
the retained boundary is
\[
             p b_0-\left(q+p\sum_{i\ne0,j}q_i(u)\right) f .     \tag{3}
\]
In fact filling the distance-one tori caps the corresponding
base holes and extends the circle bundle. The remaining
annulus bundle is \(T^2\times I\), so any last primitive
slope works, even \(p=0\). The homology relation
\(\sum b_i=0\) gives (3) directly and the column is primitive.
With no last slope the base caps to a disk and use (3) with
\(p=1,q=0\) and the sum over all fillings. Formula (3) is
a shear by an affine function followed by a fixed sign
change, hence still has form (2), even when its entries are
no longer affine.

If the retained boundary is \(T_*\) this completes the branch
with all parameters. Otherwise replace the piece by this
filling on the neighboring piece in its fixed gluing coordinates.
The remaining tree can be used as it stands. If a constant
slope results, perform the constant filling and decompose
afresh as above.

### What is left when no piece can be removed

Make the following finite list of exceptional conditions.

* On a hyperbolic piece, choose disjoint embedded horocusps.
  List, on each torus being filled, all slopes of length at
  most 7 on the chosen cusp torus. Put equality with any one
  of these slopes on the list.
* On a Seifert piece write each variable column as \((p,q)\)
  in section and fiber coordinates. Put \(p=0,1,-1\) on the
  list, omitting any equation that holds identically.

Each condition is a finite union of **proper** affine spaces
on the current parameters by the lemma. For the hyperbolic
pieces this uses removal of constant slopes. For the Seifert
pieces an identically zero \(p\) would also give a constant
slope by primitivity.

Off the list, each hyperbolic piece stays hyperbolic by
[Futer, Kalfagianni and Purcell, Theorem 1.1](https://users.monash.edu/~jpurcell/papers/futer-kalfagianni-purcell.pdf#page=2).
Indeed \(7>2\pi\), and at least one cusp stays unfilled.
Its retained boundaries are incompressible. The fibration of
each Seifert piece extends, and any filling that was not
identically at distance one gives an exceptional fiber.
Thus the base has either at least two boundary components,
or one boundary component and at least two exceptional fibers.
Otherwise the piece could have been removed by (3).

For clarity, the boundary groups of such a Seifert piece inject.
Modulo the central regular fiber, the group is the free
product of the cyclic groups of the exceptional points
and a free group on all but one boundary loop. Each boundary
loop has infinite order there. For the omitted one use the
product relation, giving a word of infinite order also in
the disk case since there are at least two distinct factors.
The regular fiber itself has infinite order, for example by
mapping it to 1 in the additive rationals, choosing section
values \(-q_i/p_i\) at filled tori and using a remaining
boundary to make the sum zero. Thus both generators give an
injected copy of \(\mathbb Z^2\).

The normal form theorem for amalgamated free products now
injects the group of \(T_*\) into the filled manifold.
This is impossible for a solid torus. **Only the listed
proper affine spaces need further consideration.** Recurse
on each of them using integer coordinates. The branches
need not be disjoint, since each asks for all unknot points
in the indicated space.

This recursion terminates. Restriction drops parameter
dimension. At fixed dimension, constant fillings decrease
the number of unfilled tori other than \(T_*\). Sphere
splitting cannot increase that number. Removing a Seifert
leaf consumes at least one variable torus, since a leaf
with no such torus that met the test would already be a
solid torus on an incompressible gluing torus. It introduces
at most one new filling. In the equal-count case the number
of pieces strictly decreases until the next restart. These
observations also cover dimension zero.

### Effectivity details

For this argument no minimality or uniqueness algorithm
for the piece tree is necessary. Here is one slower way to
justify all the data used in the proof.

* Enumerate finite descriptions of connected sums and torus
  gluings of the indicated pieces, with boundary markings.
  Allow separate solid torus pieces as whole summands.
  Test a positive identification with the given triangulation
  by enumerating common subdivisions and simplicial isomorphisms,
  keeping track of the induced maps on the boundary tori.
  Dovetail the tests. In the summand with the distinguished
  boundary take only trees with boundary-injective vertices
  or a single solid torus. The explicit product presentations
  above give the check for Seifert vertices. Alternatively,
  to discard other summands one can enumerate separating
  spheres and identify only the capped distinguished summand.
  The decomposition theorem guarantees such a presentation.
* For hyperbolic vertices one can use geometric **ideal
  polyhedra**, whose existence is recalled in
  [Futer, Hamilton and Hoffman, §2](https://arxiv.org/pdf/2102.12524#page=6).
  No geometric ideal triangulation assumption is needed.
  Enumerate combinatorial face pairings of finite convex
  ideal polyhedra and compatible disjoint small horospheres.
  Require a manifold with torus links, isometric face
  pairings matching the truncations, and total angle \(2\pi\)
  around each edge. These give the complete metric since
  the matched horospherical sections are compact flat tori
  and the edge neighborhoods are nonsingular. The truncated
  combinatorics supplies a topological triangulation.
* These finite geometric data can be found with real
  algebraic coordinates. In the hyperboloid model use future
  lightlike vectors for the decorated ideal vertices, planes
  for the faces and Lorentz matrices for the pairings.
  Incidence, convexity, disjoint truncations and matching
  decorated vertices are semialgebraic conditions. For the
  angle sum, normalized face normals give the cosines and
  positive sines by algebraic operations. Multiply the
  corresponding unit complex numbers in cyclic order, requiring
  return to 1 after exactly one turn. Counting crossings of
  the positive ray by the successive arguments (each increment
  strictly between 0 and \(\pi\), counting the arrival but
  not departure) uses only signs. Thus real closed field
  transfer gives algebraic witnesses whenever real ones
  exist. The induced flat cusp polygons and hence the
  translation lattice of a marked cusp are computed by
  Euclidean development, also algebraic. A positive lower
  bound on the smallest singular value of the two lattice
  generators bounds the integer coordinates for length 7.
  Taking the slightly larger rational cutoff avoids any
  transcendental comparison.

This proves (1). For just the yes/no question whether a
whole family consists of unknots there is an alternative:
enumerate successful simplifications by spheres, constant
fillings and (3), ending at a solid torus. Dovetail this
with finding one parameter with nonabelian finite quotient
of the knot group, as in the
[finite quotient argument](jones-subspace.md#consequences-for-twists).
If the entire family is unknotted the simplifications must
succeed, since finitely many proper affine subspaces cannot
cover an integer lattice. This version needs no numerical
cusp information.

## Consequences for Jones detection

Apply (1) to each affine space in the
[Jones-one description](jones-twist-loci.md). After empty
integer intersections are discarded, a space is covered by
the unknot locus if and only if a single component contains
it. Indeed in free integer coordinates any finite union of
proper affine subspaces misses an integer point. For example
with \(N\) such subspaces in dimension \(b>0\), the grid
\(\{0,\ldots,N\}^b\) has more points than the sum of their
grid intersection sizes, each at most \((N+1)^{b-1}\).
This gives a finite decision and a way to extract a parameter
when detection fails. Even the alternative yes/no procedure
above suffices.

In particular **for each input \(G\)** there is a terminating
decision algorithm for the existence of a nontrivial Jones-one
knot of canonical genus at most \(G\). Here are details of the
finite generator step to make the extent of this conclusion
precise. Compare [Stoimenow, Theorem 2.8](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/BF32A3B787AC3EF74EF7B0F858287322/S0013091515000498a.pdf/application_of_braiding_sequences_ii_polynomial_invariants_of_positive_knots.pdf#page=10)
on reverse braiding sequences.

Regard each crossing of a base diagram as a box with an odd
signed number of antiparallel crossings. The base is obtained
by drawing just one crossing per box. Replacing it by the box
does not change diagram genus. Each added pair creates two
extra Seifert circles with the same outside oriented smoothing.
On the signed word of the base use the
[interlacement rows and the tangle slide](jones-seifert-flow.md#simplifying-the-actual-knot).

* An isolated box can be erased. One can also expand that
  odd box first, since all its names are isolated in the
  expanded word. The two traversals of an antiparallel
  string visit its crossings in opposite order.
* For two boxes with equal nonzero rows one may transfer
  **any even amount** of signed writhe from one to the other.
  The two-tangle between them can be rotated a full turn,
  introducing opposite full twists at its two ends. As in
  the slide, both ends have opposite strand orientations,
  so this gives opposite increments in oriented writhe.
  This changes neither the internal diagram nor any of its
  other boxes. In particular inside a given nonzero row
  class one can redistribute the odd integers arbitrarily
  subject to their sum.
* In a class of size at least three, make two weights \(1,-1\)
  by transfer to a third and erase that pair by the half-turn
  slide. Boxes inside are just rotated with the tangle. Their
  signed writhe is unchanged. The new base word is obtained by
  deleting the two names, so its binary rank cannot increase.

These operations terminate with at most two boxes per distinct
nonzero label. By the [binary bound](jones-seifert-flow.md#the-formula)
there are at most \(12g-6\) boxes if the remaining diagram
genus is \(g>0\), and none at genus zero. This argument also
covers composite diagrams. On each resulting base one variable
per label suffices by the full-turn transfer.

Enumerate the finitely many oriented knot projections up to
\(12G-6\) crossings for \(G>0\), retaining diagram genera at
most \(G\). This only requires planar rotation systems of
four-valent graphs with one opposite-edge circuit. All signs
and odd box weights come from full twists starting at a single
choice of signs. Every resulting diagram still has genus at
most \(G\) and every knot of canonical genus at most \(G\)
occurs. Apply the decision above to each base. At \(G=0\)
there is just the unknot.

The quantifier over \(G\) matters. The argument gives no
uniform genus at which checking can stop and no conclusion
that the two families of affine spaces agree for all bases.
It is a reduction of the general problem, not its resolution.
