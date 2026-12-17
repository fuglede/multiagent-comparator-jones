# Main results, ranked for publication

**The general Jones unknot question remains open in this repository.**
There is no certified counterexample and no [Comparator solution](Challenge.lean).

I would lead with the arborescent theorem. For a short communication,
the quickest result to circulate is [the proof of Lee's Conjecture 5.7](notes/jones-burau-deviating-rank.md).
The ranking below weighs mathematical scope, how directly the result
answers a stated question, and how much verification or exposition
remains. It groups related notes into potential papers. It makes no
claim of priority.

**Proof status.** Unless marked **Lean**, these are paper arguments
awaiting independent review. Some have exact calculation certificates
or Lean proofs of individual steps. The links give the hypotheses,
proofs and verification boundaries. The [research guide](notes/jones-research-guide.md)
organizes the material by approach.

## 1. Jones bounds on crossing number and finiteness for graph homology spheres

[Working paper](output/pdf/jones-arborescent.pdf) ·
[Source and reproduction](papers/README.md) ·
[Lean proof map](papers/VERIFICATION.md)

For every arborescent knot of determinant one, let \(\kappa\) be
the coefficient of \(\theta^2\) in \(|V_K(-e^{-i\theta})|^2\).
The [crossing number bound](notes/jones-crossing-bound.md) gives
\(c(K)\le 5\kappa/24\), with equality exactly for sums of copies
of \(T(3,5)\) and its mirror, including the unknot. Thus the Jones
polynomial detects the unknot in the entire arborescent class.
At determinant one even a bound on \(\kappa\) leaves only finitely
many arborescent knots.

The [branched-cover theorem](notes/jones-conway-splice.md) compares
this coefficient with \(L=2\lambda_2\), using the connected LMO
coefficient in [Massuyeau and Moussard (4.1)](https://arxiv.org/pdf/2001.03358#page=12).
For determinant-one arborescent knots,
\(48L(\Sigma_2 K)\le\kappa(K)\le288L(\Sigma_2 K)\), sharply.
On graph manifold integral homology spheres, \(L\) is a nonnegative
integer with **finite sublevel sets**. Its smallest positive value
occurs precisely on the Poincaré sphere up to orientation and
standard splices of two trefoils, allowing either handedness.
For arbitrary determinant-one knots, \(\kappa-288L\) adds across
Conway spheres with canonical rational caps.

**Stability.** Corollary 1.1 gives a quantitative result near equality.
Write \(K\) as a connected sum of copies of \(T(3,5)\), its mirror,
and a remainder \(J\). There is such a decomposition with
\[
4c(J)\le\min\{5\kappa(K)-24c(K),\ 5(\kappa(K)-48L(\Sigma_2 K))\}.
\]
Bounding either deficit therefore leaves finitely many possible
remainders. The [Lean proof](Proofs/ConwayStability.lean) checks both
inequalities on the marked tree model, including internal exceptional vertices.

Section 8 of the draft gives **prime examples at every positive
integer value of \(L\)**. For each \(n\ge1\) there are \(n+1\)
prime arborescent knots with distinct Jones polynomials, all
equal to \(1-144n(t+1)^2\) through order two at \(-1\).
One of these knots has Jones span \(7n+6\), so the linear
growth in the crossing bound is necessary even for prime knots.
The [common jets and distinctness](Proofs/ConwayFamilyJets.lean)
and [exact span](Proofs/ConwaySpan.lean) are proved in Lean for all
positive \(n\) in the framed polynomial model. The geometric proofs
establish [primeness](topology/ArborescentTopology/SeriesPrime.lean),
the [oriented normalization](topology/ArborescentTopology/SeriesKnots.lean)
and [\(7n+6\le c(K_{n,n})\le11(n+1)\)](topology/ArborescentTopology/ConwayJones.lean)
over the entire ambient isotopy class.

The [cut formula and rational estimates](notes/jones-arborescent-curvature.md)
also give \(\kappa\ge48\) for nontrivial determinant-one examples.
A sum over paths controls the length of the edge maps in the
Conway tree. [Direct bracket checks](scripts/jones-crossing-bound.py)
test the reconstruction.

**Lean status.** [The detection proof](Proofs/ConwayCircle.lean) takes
two arbitrary Conway expressions whose normalized Laurent bracket is
coefficientwise equal to 1. It reduces their closure to a crossingless
circle in an explicit move calculus. [The geometric proof](topology/ArborescentTopology/Detection.lean)
realizes that reduction by an ambient isotopy to a great circle in
the round three-sphere, for every allowed marking and at arbitrary
depth. At determinant one, a placed closure that is not ambiently
unknotted has curvature at least 48. [The converse](Proofs/ConwayExact.lean)
proves that a reduction exists exactly when the bracket is a signed
monomial. [The main calculation](Proofs/ConwayMain.lean) constructs
a marked drawing from the input, proves the bounds and characterizes
equality for the charged cost. The [tensor calculation](Proofs/ConwayConnected.lean)
and [finite list of marked forests](Proofs/ConwayForest.lean) cover
the corresponding statements for the combinatorial models.
[Both sharp comparison constants](Proofs/ConwaySharp.lean) are
attained in these models. The [splice proof](Proofs/ConwayRawSplice.lean)
now constructs both rational caps and charts at any integral unit cut.

[The proof map](papers/VERIFICATION.md) distinguishes these statements
from the [marked boundary maps](Proofs/ConwayWordPath.lean) and
[connector homology](Proofs/ConwayPants.lean).
[Projection invariance](topology/ArborescentTopology/AmbientJones.lean)
identifies every coefficient of the oriented state sum of a connected
Conway presentation with the Jones coefficient of the embedded knot.
The [minimum crossing bound and equality classification](topology/ArborescentTopology/TorusEquality.lean)
are verified. Identification with LMO and realization of arbitrary graph
homology spheres remain paper arguments. There is no formal implication here for
arbitrary braid closures.

[Exact calculations](scripts/jones-conway-splice.py)
also check the four-fibre splice. Extensions give
[at most two Jones-one rational fillings, with a precise exception](notes/jones-rational-fillings.md),
and [detection with knotted parallel strands](notes/jones-parallel-curvature.md)
under two low-order tests on the companions.

The [six-label theorem](notes/jones-six-labels.md) extends
the detection argument to every diagram with at most six
distinct nonzero interlacement rows, with arbitrary multiplicities.
The extra case is an octahedral projection. Its proof uses
[exact identities](scripts/jones-octahedron.py) in independent
Laurent variables.

## 2. Jones detection through canonical genus two and through seven labels

**Every diagram of a counterexample needs interlacement rank
at least six and at least eight distinct nonzero rows.**
The [genus-two proof](notes/jones-genus-two-cover.md) covers
every knot admitting a diagram for which Seifert's algorithm
gives genus at most two. The [seven-label theorem](notes/jones-seven-labels.md)
also handles diagrams of higher genus by comparing coefficients
at opposite ends of the state sum. Both allow unbounded
crossing numbers.

The [block argument](notes/jones-genus-two-blocks.md) reduces
the problem to planar graphs on five vertices. The
[affine calculation](notes/jones-genus-two.md) classifies
the Jones-one lengths on seven graph types. Of the
[69 families](notes/jones-genus-two-families.txt), 25 admit
local diagram moves. For the other 44, [a group calculation](scripts/jones-genus-two-cover.py)
proves that the double branched cover is simply connected for
all parameter values. It uses loops in a coset graph to handle
variable powers.

I would publish this after the arborescent theorem, which
supplies a key reduction. The main review priorities are the
diagram moves, completeness of the affine calculation and
the checkerboard conventions for the cover presentation.

## 3. What Jones one forces for a four-braid

A four-braid closing to a knot with Jones polynomial one has
**writhe \(\pm1\) or \(\pm3\)**. Its Alexander and HOMFLY-PT
polynomials are both one. This rules out the proposed
nonconstant HOMFLY-PT candidates in the setting of
[Korzun, Lanina and Sleptsov](https://arxiv.org/abs/2402.02553).
Detection when all three polynomials are one remains open here.

The [writhe bound](notes/four-strand-unitary-obstruction.md)
and [fifth-root spectrum](notes/four-strand-fifth-spectrum.md)
reduce the last case to a [lattice calculation with 20 orbits](notes/four-strand-fifth-axis.md).
The proof is independent of braid length. A publication should
include a reproducible certificate for the orbit calculation.
The [four-braid guide](notes/four-strand-run-guide.md) collects
further restrictions and detection for several infinite families.

## 4. Lee's deviating subgroup has countably infinite rank

The [short proof](notes/jones-burau-deviating-rank.md) answers
[Donsung Lee's Conjecture 5.7, version 3](https://arxiv.org/pdf/2405.16607v3#page=32).
The key observation is that the inverse square of a braid-section
generator lies in Lee's free quaternionic group. Adjoining this
element to the deviating subgroup makes the latter a nontrivial
normal subgroup of infinite index in a free group. The proof also
describes the abelianization as a free Laurent module.

This has the shortest path to external checking. It uses Lee's
theorems and a covering graph argument. Its brevity favors a
short note or inclusion with the [Farey graph results](notes/jones-rank-one-farey.md).

## 5. Stoimenow's minimum for diagrams with two negative crossings

For every even \(p\ge4\), the minimum of the degree-three
Jones invariant \(v_3\) over knot diagrams with \(p\) positive
crossings and two negative crossings is **\(p-p^2/2\)**.
The minimizers are exactly the pretzel diagrams
\((a_1,\ldots,a_k,2)\) with \(a_i\in\{1,3\}\) and \(\sum a_i=p\).
The [paper proof](notes/jones-two-negative-minimum.md) answers
[Stoimenow's Conjecture 7.1](https://arxiv.org/pdf/math/9803073#page=23).

This is a short-paper candidate. It uses Fiedler's Gauss diagram
formula, two counts of directed paths, and the plane embedding
condition for equality. [Lean](Proofs/JonesTwoNegativeMinimum.lean)
checks the inequalities from eight crossings on and the numerical
equality conditions. The [checker](scripts/jones-two-negative-minimum.py)
also tests the six-crossing case. Review should focus on the
orientation conventions and the passage from equality to the
pretzel projection.

The [sharp comparison for positive diagrams](notes/jones-positive-comparison.md)
gives **\(v_3\ge8v_2-4\)** for connected interlacement,
in particular for prime positive knots. Equality is attained
at every positive integer \(v_2\). This proof uses smoothing
and a parity count, with [Lean checks of the local arithmetic](Proofs/JonesPositiveComparison.lean).
For arbitrary positive diagrams the
[bound \(v_3\ge4v_2\)](notes/jones-sparse-negative.md) holds
with a complete equality classification.

## 6. Jones detection with few neighbors at each negative crossing

Suppose each negative crossing interlaces just two crossings,
both positive. Form a graph on the distinct pairs that occur
as these neighborhoods, joining two pairs when their members
interlace. **If this graph has neither a four-clique nor an
induced octahedron, the Jones polynomial detects the unknot.**
An octahedron has all edges on six vertices except three
disjoint pairs. **Detection also holds with at most four distinct
neighborhoods**, including the four-clique itself. The octahedron
as the entire graph is also settled. Thus a counterexample in
this class must contain one of the two configurations as a
proper induced subgraph.

The [two-obstruction theorem](notes/jones-triangle-obstructions.md)
shows that on circle graphs the absence of both configurations
is equivalent to independence of the triangle boundaries in
the binary cycle space. In fact,
one can successively remove triangles having an edge used only
once. If this gets stuck, the chord word gives one of the two
forbidden graphs. Without four-cliques, the octahedra generate
all integral relations on the triangle boundaries.

The [proof](notes/jones-independent-triangles.md) allows
arbitrarily many triangles to share an edge. It uses the original
diagram before cancellations, with no restriction on the other
positive crossings. The [diagram checker](scripts/jones-sparse-cycles.py)
uses this deletion test and computes the coefficients. The
[26- and 54-crossing examples](scripts/jones-triangle-obstructions.py)
realize both obstructions with vanishing second and third coefficients.

The [degree bound](notes/jones-pair-degree.md) detects both examples.
At 26 crossings the leading terms cancel, but the fourth coefficient
is 30. At 54 crossings the leading term is \(t^{12}\). The proof
handles arbitrary outside positives for the four-clique, and gives
an infinite family of complete graphs with both low coefficients
zero and known leading term. [Lean](Proofs/JonesPairDegree.lean)
checks the numerical estimates.

For the [octahedron](notes/jones-pair-octahedron.md) the outside
positives are again arbitrary. A polynomial remainder of degree
at most seven restricts the span of each positive component.
At equality a chain of twins forces the additional rank needed
for strictness. [Lean](Proofs/JonesPairOctahedron.lean) verifies
the table of possible short polynomials and the inequalities.
The [examples](scripts/jones-pair-octahedron.py) reach the
boundary with up to 90 crossings.

For [a complete graph on any number of pairs](notes/jones-complete-pairs.md)
with at least three vertices, assume only that the outside
positives are mutually noninterlacing. If the second and third
coefficients vanish, **the fifth coefficient is strictly negative**.
The fourth is positive through 25 pairs. At 26 it can vanish,
and at 47 it can vanish even without opposite-sign equal rows.
The proof uses fourth moments of independent draws of vertices.
[Lean](Proofs/JonesCompletePairs.lean) checks the inequalities
and [a separate character product](scripts/jones-complete-pairs.py)
confirms both examples.

The [tree extension](notes/jones-complete-trees.md) allows
interlacing outside positives, including chains of arbitrary
length attached to the complete graph. It gives exact formulas
for both coefficients under the two low-order equations.
A [39-crossing example](scripts/jones-complete-trees.py) with
an attached square has \(V(e^h)=1-576h^5+O(h^6)\).

The [bouquet theorem](notes/jones-clique-bouquets.md) covers
arbitrarily many four-cliques, triangles and edges sharing
one vertex. Here the outside positives must be mutually
noninterlacing and each must see a clique. The proof combines
the two low coefficients with a sign test on \(t>1\) and a
calculation of the highest degree. The sign test works even
when the cliques attach at different vertices. It finds a real
zero on a [60-crossing diagram](scripts/jones-clique-bouquets.py)
with \(V(e^h)=1-984h^5+O(h^6)\). [Lean](Proofs/JonesCliqueBouquets.lean)
checks the numerical bounds and cases.

For [trees of cliques](notes/jones-nested-cliques.md) with
independent outside positives, a real-zero test and the lowest
Jones term give detection for several families of nested
supports. Clique size and depth of attachment are unbounded.
The [forest extension](notes/jones-clique-support-forests.md)
allows overlapping supports and gives the exact span \(31r-1\)
on a chain of \(r\) four-cliques with \(41r+2\) crossings.
The [checker](scripts/jones-nested-cliques.py) recovers both
end terms independently by gluing two-by-two matrices.

The [clique separator reduction](notes/jones-clique-separators.md)
shows why, when the second and third coefficients vanish,
at most one piece per connected interlacement summand can
carry a cycle independent of all triangles.

The [forest neighborhood proof](notes/jones-forest-neighborhoods.md) combines
the positive comparison in §5, five Jones coefficients and the
determinant. The excess of cycle rank over the triangle count
splits into two cycle ranks. A Fibonacci bound on induced
paths controls the short cycles when this excess is one.
The [examples and checks](scripts/jones-forest-neighborhoods.py)
include classical diagrams with a \(K_4\) minor and triangles
sharing edges. [Lean](Proofs/JonesForestNeighborhoods.lean)
checks the induction given the path decomposition.

The [chord height proof](notes/jones-chord-heights.md) puts an
integer height on a circle graph with a triangle basis. Every
induced cycle then has length at most six. For a diagram with
vanishing second and third coefficients, plane parity bounds
the number of induced pentagons by twice the number of squares.
The [interval checks and 95-crossing example](scripts/jones-chord-heights.py)
verify the exceptional pentagon configuration. [Lean](Proofs/JonesChordHeights.lean)
checks the parity deductions and final inequality.

The [cycle edge argument](notes/jones-cycle-edge.md) extends
this to a triangle basis on the edges that belong to triangles.
If an extra cycle uses an edge outside all triangles, deleting
that edge reduces the count of short cycles to a bound on paths
between two vertices. The [checks](scripts/jones-cycle-edge.py)
include two full Jones sums and [Lean](Proofs/JonesCycleEdge.lean)
verifies the numerical bounds.

The [wheel block argument](notes/jones-wheel-blocks.md) covers
four-spoke wheels and gives a more general test by counting
graphs on four and five vertices. It pairs additions that
reuse one edge with additions that reuse three in a block
whose triangles form a cycle basis. Under the theorem with
connected interlacement and a wheel,
vanishing through degree five [requires at least 37 triangles](notes/jones-wheel-blocks.md#how-many-triangles-are-needed-with-a-wheel).
Each four-spoke wheel contributes at least 102 to the
lower bound on eight times the triangle count.
[Lean](Proofs/JonesWheelBlocks.lean) checks the
local bounds and [exact sums](scripts/jones-wheel-blocks.py)
verify the new wheel and label contributions.

The [region theorem](notes/jones-chord-period.md) handles
the geometry of the extra cycle. In the exceptional piece
exactly one bounded region of the chord arrangement lies
outside every triangle. All induced cycles enclosing it have
the same total length using edge weights one and two.
The [geometric checks](scripts/jones-chord-period.py)
compare this length with a spanning tree calculation.
The [nested pentagon proof](notes/jones-nested-pentagons.md)
excludes period ten. The [period nine proof](notes/jones-period-nine.md)
handles the overlap between different patterns. In the
[82-crossing example](scripts/jones-period-nine.py)
six pentagons use one square in three different ways.

The [common level proof](notes/jones-common-levels.md)
reduces periods seven and eight to enclosing cycles through
one vertex. Splitting it gives a connected graph with a
triangle basis. The [final path count](notes/jones-independent-triangles.md)
bounds the short cycles in the resulting one or two blocks.
The [five classical examples](scripts/jones-independent-triangles.py)
include twelve enclosing pentagons in a 76-crossing diagram.
[Lean](Proofs/JonesIndependentTriangles.lean) checks the main
inequalities. The proof leaves the case of dependent triangles
open, including graphs containing a \(K_4\).

The main review priorities are the reductions of signed
diagrams, the Taylor terms for intersecting cycles, the
determinant argument at a shared vertex and the passage from
chord intervals to path counts. I would develop this as a
separate paper after the positive comparison.

The proof includes the cases of
[edge-disjoint triangles](notes/jones-pair-twins.md) and
[partial 2-trees](notes/jones-partial-two-trees.md).
The [block estimates](notes/jones-two-tree-blocks.md)
bound the effect of adding a triangle along an edge.
The [full polynomial algorithm](scripts/jones-two-trees.py)
uses five entries per edge for a partial 2-tree with labels
supported on cliques. The [checks](scripts/jones-partial-two-trees.py)
include both signs of effective length and repeated labels
on four vertices.

**Reducing the diagram.** Jones one forces the graph on pairs
to have [at most one more independent cycle than triangles](notes/jones-positive-comparison.md#a-cycle-rank-obstruction)
on each connected interlacement summand. A
[directed cut argument](notes/jones-pair-twins.md#a-sharper-variation-bound)
then reduces the graph on the other positive crossings to
components of size at most four or one explicit seven-vertex
case. The [component argument](notes/jones-pair-components.md)
handles joins between components. If a nonisolated outside
crossing still meets two pairs, the
[overlap calculation](notes/jones-overlapping-pairs.md)
handles the extra triangle created by the substitution, even
if it shares an edge with an existing triangle. A
[37-crossing example](scripts/jones-overlapping-pairs.py)
has \(V(e^h)=1-210h^5+O(h^6)\).

**Sharpness.** With independent triangles, if the full
interlacement graph is connected and the graph on pairs
has **one through fourteen triangles**,
the first five coefficients of \(V(e^h)-1\) suffice. A
[325-crossing example](scripts/jones-fifteen-triangles.py)
with fifteen triangles has \(V(e^h)=1+2226h^6+O(h^7)\).
The [branch checker](scripts/jones-triangle-determinant.py)
finds factors 7 and 37 in its determinant.

**Coefficient and determinant proofs.** In the triangle-free
case the two derivatives force a tree or a single cycle with
trees attached on each reduced connected summand. The
[cycle calculation](notes/jones-sparse-cycles.md) uses a
fourth-order formula and a cycle trace to exclude all but
arborescent unknots. It gives nontrivial knots whose Jones
polynomials first differ from one at any prescribed order
\(r\ge4\), with at most \(4r+3\) crossings. This argument
uses the arborescent result in §1.

With [one triangle](notes/jones-sparse-triangle.md) the fifth
coefficient is strictly negative when the first four vanish.
For \(t\ge1\) triangles after the reductions, the
[upper rank argument](notes/jones-many-triangles.md) handles
cycle rank \(t+1\). It proves \(c_5-6c_4<0\) when the lower
coefficients vanish, where \(c_j=[h^j]V(e^h)\). Examples with
\(2k\) triangles first differ from one by \(-12k(k+8)h^5\).

At rank \(t\), the [tree of triangles proof](notes/jones-triangle-tree.md)
gives the sharp threshold and a full polynomial recursion with
two entries at each vertex. The
[determinant cut](notes/jones-triangle-determinant.md) finishes
the proof for arbitrarily many triangles. At a shared vertex,
two branches whose first entries have a common divisor force
it into the determinant of the entire knot. This bounds the
number of branches that can contribute positively to the
fifth-order estimate. [Lean](Proofs/JonesTriangleDeterminant.lean)
checks the cut arithmetic and the local bounds.

## 7. The image of the spherical tangle invariant

The integral two-by-two matrices realized up to overall sign are
**exactly those whose determinant is an integer square**, including
zero, with closed components allowed. This answers both
[questions 1a and 1b in Chapter 5 of Chung's thesis](https://arxiv.org/pdf/math/0506004#page=90).

The [marked determinant formula](notes/jones-marked-determinants.md)
gives the stronger structural statement. At determinant one, all
signed resolutions of any number of marked pairs are the principal
minors of a single integral symmetric matrix. Two marks give the
square identity even at singular base matrices. Smith form gives
the converse. This is another short-paper candidate. Check the
boundary conventions against Chung's invariant and later literature
before claiming novelty.

## 8. Classification of the largest constant Jones twist families

Allow independent antiparallel full twists at every crossing of
any \(c\)-crossing knot diagram of diagram genus \(g\).
An affine family with a fixed Jones polynomial has dimension
at most \(c-g\). **At equality every member is the unknot.**
For any prescribed polynomial, tuples giving nontrivial knots
in a box of radius \(B\) therefore number \(O((1+B)^{c-g-1})\)
on each fixed diagram of positive genus.

The [classification](notes/jones-maximal-dimension.md) gives
exactly the families attaining equality. Successively delete
whole classes of equal interlacement rows, lowering binary rank
by two each time. The signed lengths in each deleted class must
sum to zero. A [checker](scripts/jones-maximal-dimension.py)
decides constancy for a proposed family in this dimension.

When the moving labels span all \(2g\) binary dimensions,
[the upper bound drops to \(c-g-3\)](notes/jones-near-dimension.md).
In fact there must be at least \(g+3\) independent equations
among the moving totals alone. The extra gap uses a
[nonvanishing theorem for graph reliability](notes/jones-cycle-hyperplane.md)
and a [pairing argument in a Gauss sum](notes/jones-maximal-parity.md)
at the fourth root of unity. With one circle in the opposite
smoothing, the proof excludes spanning constant lines through
genus four. The [spanning family checker](scripts/jones-near-dimension.py)
applies these tests separately to the graph factors.

This is a candidate for a separate short paper. The proof uses
the second derivative at \(1\), the signs at \(\mathrm i\) and
the determinant at \(-1\). [Lean](Proofs/JonesMaximalDimension.lean)
checks character independence and portions of the linear algebra.
A [second Lean file](Proofs/JonesNearDimension.lean) checks
the dimension count and parts of the Gauss sum calculation.
The [cycle space file](Proofs/JonesCycleHyperplane.lean) checks
the local pole algebra and the final dimension implication.
The main points for review are the two specialized state sums
and the passage from the resulting groups to geometric cancellations.

## 9. Deciding detection at any fixed canonical genus bound

For full twists along a fixed collection of disjoint disks, the [Jones-one parameters](notes/jones-twist-loci.md)
and the [unknot parameters](notes/jones-unknot-loci.md) each form
a computable finite union of rational affine subspaces intersected
with the integer lattice. Comparing the two decides detection in an
entire twist family. Finitely many generators then give a decision
procedure for **any input bound on canonical genus**. There is no
known stopping genus for the general problem.

The [crossing circle theorem](notes/jones-parallel-circles.md)
adds a test for a disproof. A Jones-one line moving a spanning set
of distinct binary crossing labels would give nontrivial knots at
all but finitely many parameters. After division by the gcd,
its [odd-rate labels](notes/jones-three-odd-components.md) must
miss at least three dimensions. The proof bounds the order of
vanishing of a graph polynomial at \(-1\) by eight for up to
three odd components, and this bound is sharp. For
[trees of odd components](notes/jones-odd-tree.md) of any size,
the exact order is a sum of ones, twos and fours under a
condition on vertex sums. A [spanning tree formula](notes/jones-odd-cactus.md)
extends this result to cycles meeting at single vertices
when each interaction on a cycle is an alternating square.
For [two-terminal networks](notes/jones-odd-networks.md),
minimum spanning trees give the first possible coefficient
even with overlapping cycles.

The [reliability obstruction](notes/jones-reliability.md) rules out
spanning lines for all braid diagrams and all diagrams of
Seifert genus at most two. In braid diagrams of genus at
least two, [moving rank one below full](notes/jones-braid-defect-one.md)
forces a pair of opposite rates that can be
[removed by isotopy](notes/jones-braid-pair-slide.md).

The highest priority for review is the behavior of exceptional
Dehn fillings in the topological recursion. The [Lean module](Proofs/JonesUnknotLoci.lean)
checks slope arithmetic. The full decision algorithm has not been
implemented.

## 10. Limits of finite Jones tests, even on hyperbolic four-braid knots

For any finite set of roots of unity and any finite derivative
orders, there are hyperbolic knots of braid index exactly four
and unbounded genus that agree with the unknot on all those tests,
yet have nonconstant Jones polynomial. The [construction](notes/four-strand-cyclotomic-jets.md)
gives explicit words for the polynomial conditions and an existence
argument for the geometric conclusion.

On the specified writhe-three [half-twist fold](notes/four-strand-half-twist-fold.md),
a [finite inversion-closed set of tests](notes/four-strand-finite-tests.md)
suffices exactly when at least one corresponding Burau
specialization is faithful. Higher derivatives do not change that
criterion. A related [connected-sum theorem](notes/jones-vanishing-jets.md)
shows that determinant-one Jones expansions at \(-1\), truncated
to any fixed order, form a group under multiplication.

For the determinant and derivatives at \(+1\), an explicit
[cycle construction](notes/jones-cycle-arcs.md) uses at most
**\(12k+8\) crossings** for every \(k\ge2\). It gives knots with
\[
        V_K(-1)=1,\qquad V_K(e^z)=1+3(-2)^k z^{k+1}+O(z^{k+2}).
\]
All twist strings have length two or four.

Even at **bounded canonical genus**, the determinant and an
arbitrarily long initial segment of the Jones polynomial can
agree with the unknot. For every even \(L\ge2\), a
[genus-fourteen construction](notes/jones-theta-gap.md) gives
\[
        V_K(-1)=1,\qquad V_K(t)=1-t^{3L-4}+O(t^{3L-3}),
        \qquad V_K''(1)=-192.
\]
The gap follows from a binary rank test on the long paths of
fourteen theta blocks. The first nonconstant term comes from a
unique triple of blocks. The proof for \(L\ge6\) is on paper.
[Removing leaf blocks](notes/jones-block-contraction.md) gives
a [complete coefficient table](notes/jones-theta-gap.md#complete-coefficient-table)
that covers \(L=2,4\) as well and gives the highest term
\(t^{14L+16}\) for all these knots.

## 11. Certified Jones and Khovanov calculations in Lean

**Lean on main.** The library proves [Jones invariance under the specified
Markov moves](notes/jones-markov-invariance.md) and unknot detection
for [at most three strands](Proofs/ThreeStrandBurauSpecialization.lean),
[braid words of length at most twelve at any width](Proofs/TwelveCrossingDetection.lean),
and [crossing excess at most six](notes/jones-six-excess-detection.md).
Excess here means word length minus the number of strands plus one.
The length bound concerns braid words. It does not cover every
knot of diagram crossing number at most twelve.

**Fourteen crossings on a separate branch.** The
[Lean theorem at commit 55a567bb](https://github.com/fuglede/multiagent-comparator-jones/blob/55a567bb2bde6918983e260e9f17dcdd2ede08df/Proofs/FourteenCrossingDetection.lean)
extends the word-length bound to **fourteen** at any width.
The [certificate notes](https://github.com/fuglede/multiagent-comparator-jones/blob/55a567bb2bde6918983e260e9f17dcdd2ede08df/notes/fourteen-crossing-reduction.md)
report kernel replay and an audit using only the three permitted
axioms. The [integration record](tasks/fourteen-crossing-detection.md)
identifies conflicts with the twelve-crossing files on main.
Integration and kernel replay on main remain open.

On five strands, Lean excludes [all proper powers with knot
closure](Proofs/FiveStrandProperPowers.lean) from the Jones-one
class. For a power of exponent \(n>0\) with \(m\) full twists,
[Jones one requires](notes/five-strand-twisted-proper-powers.md)
\(\gcd(n,|m|)=1\) and \(n\mid 6-150m^2\). The [Bigelow
insertion theorem](notes/five-strand-trace-obstructions.md)
shows that appending any nonzero integral power of the indicated
Burau kernel commutator to the standard five-strand unknot braid
changes its Jones polynomial.

The homology library proves Markov invariance of the
[canonical Bar–Natan filtration](Proofs/BarNatanMarkovFiltration.lean)
and of [ordinary reduced Khovanov homology over the two-element field](notes/kh-ordinary-graded-invariance.md).
A [sound counterexample test](Proofs/KhovanovGradedMarkov.lean)
combines exact Jones coefficients, knothood and homology rank.
No accepted counterexample is known here. For a formal methods
paper, the strongest contribution is the verified chain of
computations and moves from the original braid definitions.

## 12. Sharp knot determinant bounds from sums of squares

Take a genus \(g>0\) Seifert surface whose symmetrized Seifert
matrix has nonzero diagonal and is diagonally dominant within
each sign. The [component counting argument](notes/jones-seifert-squares.md)
shows that determinant one requires both signs to split entirely
into pairs, with equality in the dominance condition. If there
are no such pair components, the sharp lower bound for
\(|V_K(-1)|\) is **\(2g-1\)**, with two exceptions. It is
three in genus one and nine in genus six. The entries between
signs are unrestricted.

There is a second bound for a diagram of Seifert genus \(g>0\)
whose distinct nonzero binary interlacement rows are independent,
each with nonzero signed total. Invert the interlacement matrix
on representatives.
If each label has at most as many same-sign neighbors in this
graph as the absolute value of its signed total, then
**\(|V_K(-1)|\ge 2g+1\)**. A planar fan realizes equality in
every genus. The [sum of squares proof](notes/jones-independent-squares.md)
counts odd determinants. It also excludes determinant one whenever
both sign blocks are Gram matrices of integral vectors, even if
the degree condition fails.

Within the same independent-label class, with no degree condition,
[local Laurent coefficients](notes/jones-independent-six.md)
exclude Jones one through genus six. A counterexample needs
[at least five labels of each sign](notes/jones-independent-signs.md)
in every genus and at least six of each through genus ten.
If the [two sign blocks are positive semidefinite](notes/jones-independent-lattices.md),
even unimodular lattices force genus at least nine.

For arbitrary diagrams the [integral lift](notes/jones-checkerboard-lift.md)
recovers a \(2g\)-row determinant for the signed Jones evaluation
at \(-1\) from the crossing word. The same matrix formula works
throughout the antiparallel twist family. Its local inequalities
give an [exponential bound on repeated braid projections](notes/jones-checkerboard-lift.md#a-family-of-arbitrary-width)
with twists of arbitrary sign, absolute length one in the
last round and sufficiently large absolute lengths elsewhere.

For individual diagrams where the signed totals share a divisor
\(d\ge2\), the [common-divisor theorem](notes/jones-common-divisor.md)
gives **\(d-1\) vanishing traces** required by Jones one. When
the opposite smoothing has multiple circles, even determinant one
is impossible. In the one-circle case, \(d\ge3\) and a single
sign on one side of the checkerboard tree's bipartite graph
suffice for detection in every genus. The other side may have
arbitrary signs. The first trace already distinguishes a
[family with determinant one](notes/jones-common-divisor.md#a-determinant-one-family).

For **all even totals**, including gcd two, a
[two-coefficient argument](notes/jones-signed-flats.md)
proves detection if one side of the interlacement graph has a
single sign and the minimal dependencies on the other side
are pairwise disjoint. Both statements use the nonempty
diagram after erasing isolated crossings and opposite pairs
of equal rows. The coefficient argument also handles some
diagrams with odd totals.

For even totals the [derivative at \(\mathrm i\)](notes/jones-at-i.md)
gives detection from the parities of the half-lengths alone.
Within one component, keep just the odd half-lengths and
remove isolates and pairs of vertices with identical neighborhoods.
A nonempty connected tree, a cycle of length at least six or
two vertices joined by three or more internally disjoint paths
suffice. The proof gives an additive graph invariant for the
imaginary part of the logarithmic derivative.
For any such graph of girth \(2g\), [a sharp congruence](notes/jones-at-i.md#a-short-cycle-congruence-for-every-bipartite-graph)
requires the edge count minus the number of odd-degree vertices
to equal \(\sum_{|C|<3g}2^{|C|/2}\) modulo \(2^{\lceil3g/2\rceil}\)
if Jones is one. The sum is over simple cycles and can be
computed in polynomial time.

On the [incidence graph of a polygon dissection](notes/jones-polygon.md)
either an **odd number of bounded faces** or **at most one
triangular end face** suffices for detection. A triangular end
face shares only one edge with the other bounded faces.
The signs on both sides are arbitrary. [Lean](Proofs/JonesPolygon.lean)
proves the bounds for the recursive sums on face trees.
The derivation from the Jones polynomial is a paper proof.
The same method gives examples with both parts of the
derivative zero outside these hypotheses.

On a triangulation with \(t\) initial zigzag faces and \(s\)
pairs of triangles added as in the [second derivative proof](notes/jones-polygon-second.md),
Jones one would force a half-length larger than \(2^{(s+t)/2}\)
in magnitude among ten specified vertices of its incidence graph.
The proof uses the real second logarithmic derivative at \(\mathrm i\).
In this family, twists of length two can simultaneously match
the first four derivatives at \(1\) and the value and first
derivative at \(\mathrm i\) of the unknot.

For even totals the [first four Jones moments](notes/jones-four-moments.md)
give a second test with **overlapping circuits**. When one
side is positive, the other side represents paths in a tree
weighted by the positive half-totals. Detection follows if
every negative path is at most as long as every positive
path. For [quadrangulated polygons](notes/jones-four-moments.md#overlapping-cycles-and-a-strictly-fourth-order-example)
the first difference from the unknot at \(t=1\) can occur
at precisely the fourth derivative.

With both signs on both sides, [zero neighbor sums](notes/jones-four-moments.md#zero-neighbor-sums-on-both-sides)
reduce the fourth moment to a count of weighted four-cycles.
For a [square on every edge](notes/jones-square-detours.md)
of a bipartite graph with \(m\) edges and minimum degree two,
the determinant is at least \(3^m\) under the stated weight
conditions. With opposite weights on the new vertices, the
shortest cycles give the first possible correction at \(t=1\).
For a single cycle of length \(r\) a closed formula proves
that the correction has order exactly \(r\).
A [two-by-two transfer](notes/jones-cycle-squares.md) handles
all \(3r\) lengths independently on a cycle. Jones one would
require a triple of signed half-lengths \((a,-a,-b)\) at
some vertex with unequal private lengths, up to permutation
and negation, with \(0<a\le b\). In particular detection holds
for equal private lengths at each vertex, including singular
determinant blocks. The [path test](notes/jones-cycle-arcs.md#the-path-test)
also gives detection with arbitrary triples at two vertices
when the other vertices have triples \((n,-n,-n)\).
For \(r\ge6\), [all central half-lengths odd](notes/jones-at-i.md#squares-on-a-cactus)
also suffice, with arbitrary nonzero private half-lengths.

With [one negative crossing class](notes/jones-one-negative-class.md)
of size \(b\), the lowest Jones degree is
\(\min(g,g-1+k-b)\). Here \(k\) is a shortest path distance
in the Seifert graph after contracting all but one negative
edge and deleting the last. For a counterexample the shortest
vertex path must be unique, \(g\) odd and \(b=g-1+k\ge g+1\).
The next coefficient forces at least four distinct positive
labels of multiplicity one, even for a singular binary form.

For [negative classes in distinct Seifert blocks](notes/jones-negative-blocks.md),
compatible shortest cycles give the lowest degree and coefficient
for any number of classes. Under the path uniqueness hypotheses
there, Jones one would force every block to consist of three paths
with signed lengths \(-b,b,l\), where \(l\ge b+2\). In this
remaining case, if all \(b\ge2\) and no circle is trivalent in
four blocks, **\(|V_K(-1)|\ge(g+1)^2\)**. A chain of blocks
attains equality in every positive even genus, while matching
the first two terms of the unknot at zero.
One [four-block junction](notes/jones-theta-gap.md) suffices
to allow determinant one, as in result 9.

I would lead this paper with the matrix theorem. Review should
focus on the two-tree construction, the realizations of equality
and the [finite tables](scripts/jones-independent-six.py) used
only in the genus-six extension.

## 13. Rational tangle detection and a single Jones representation

For any fixed rational target on \(m\ge2\) strings, recognizing
that target among all tangles by its bracket up to a signed
monomial is equivalent to Jones unknot detection. The
[construction](notes/jones-rational-tangle-detection.md) uses
\(m(m-1)\) closures at any prescribed rotational period greater
than one. Compare [Sikora's two-string theorem](https://arxiv.org/abs/2005.08162).

At each width \(N\ge4\), a noncentral braid acting by a scalar on
[one specified Jones block](notes/jones-rational-kernel.md) would
therefore give periodic counterexamples. A [four-moving-end
family](notes/jones-periodic-four-ends.md) gives an equivalence
with four-strand Burau faithfulness for any one period at least
four. These are reductions. The existence of a suitable kernel
element is a separate question.

For [five-strand powers with arbitrary full twists](notes/five-strand-wronskian.md),
a Wronskian estimate gives an equivalence at **each fixed
exponent \(n>150\) coprime to five**. Detection in that
family is equivalent to triviality of the common kernel of
the four- and five-dimensional representations in the trace
formula. The threshold is independent of the full-twist count.

## 14. Periodic knots and the annular bracket

For a knot meeting a radial cut three times, a Jones-one cyclic
knot lift at **any period \(n\ge4\)** forces the core annular
bracket for the base and every lift. The [prime-weight argument](notes/jones-periodic-three-weight.md)
needs no crossing bound. The remaining geometric question is
whether the base is isotopic to the core.

At arbitrary width, [winding congruences](notes/jones-periodic-annulus.md)
exclude even winding, [a norm at the determinant evaluation](notes/jones-annular-determinant.md)
controls all quotient determinants, and [trace separation](notes/jones-periodic-traces.md)
forces the core bracket of the lift at sufficiently long periods.
A related [large-power theorem for braids](notes/jones-large-twisted-powers.md)
gives finite tests on the base braid even with an arbitrary central
full twist. The three-intersection result supplies the clearest
starting point for a paper.

## 15. Binary formulas, twist bounds and low-genus HOMFLY reconstruction

A diagram of Seifert genus \(g>0\) gives the [full Jones polynomial](notes/jones-seifert-flow.md)
from a binary alternating form in dimension \(2g\) and at most
\(6g-3\) signed totals. Its independent-weight support consists
exactly of the bridgeless edge sets. The [subspace expansion](notes/jones-subspace.md)
has explicit product coefficients and bounds isolated Jones-one
solutions. The independent case gives the
[two-tree determinant formula](notes/jones-independent-signs.md).
In crossing coordinates each [Jones-one affine lattice](notes/jones-crossing-rank.md)
has codimension at least \(g+|\sigma|/2\) at a knot of signature
\(\sigma\).

Separately, [integral reconstruction](notes/jones-homfly-lift.md)
shows that knots of canonical genus at most two with equal Jones
polynomials have equal HOMFLY-PT polynomials. Any Jones-one
diagram of positive genus \(g\) has at least
\(\lceil(g+1)/2\rceil\) crossings of each sign. These results fit
well with the fixed-genus decision procedure. The distinction
from existing interlacement formulas should be explicit.

## 16. A braid Torelli normal form at fixed bridge number

Knots of determinant one with at most \(m\) bridges are exactly
the closures obtained from [two fixed matchings and the braid
Torelli group on \(2m-1\) ends](notes/jones-torelli.md), for
\(m\ge2\). This preserves the bridge bound. At three bridges,
[one Jones derivative](notes/jones-triple-returns.md) detects
every nonidentity element of a free subgroup normally generating
the indicated quotient. Conjugation can change the closure, so
the result does not yet extend to that entire quotient.

## 17. Ribbon disks and a graph criterion for a counterexample

A nonsplit spatial handcuff graph whose [color-two bracket vanishes](notes/jones-handcuff.md)
would produce nontrivial ribbon knots with both Alexander and
Jones polynomials one. The [rational attachment theorem](notes/jones-handcuff-unique.md)
leaves at most one possible slope for each fixed two-string
tangle. [Arborescent exteriors](notes/jones-handcuff-gaussian.md)
are excluded. No qualifying graph is known here.

The unconditional part is a set of [cycle formulas for ribbon
disks](notes/jones-ribbon-cycles.md), including a [positive
shortest-cycle contribution](notes/jones-cycle-determinant.md)
under a sign hypothesis. Those formulas and the unique-slope
theorem are the present basis for a paper.
