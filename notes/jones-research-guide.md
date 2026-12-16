# Jones detection research guide

**Status.** The [general question](../Challenge.lean) is open here.
There is no certified nontrivial knot with Jones polynomial one
and no proof of detection in all braid groups. This guide connects
several routes through the notes and gives the precise gaps between
the partial results and a solution.

The mathematical results linked below are paper arguments unless a
Lean statement is identified. A test that gives Jones one still needs
a topological argument for nontriviality. A matrix satisfying an
algebraic test still needs a tangle realizing it.

## Where the full question enters

* **Arborescent knots.** The [cut formula](jones-arborescent-curvature.md)
  proves detection and a sharp gap at determinant one.
  The [path expansion](jones-crossing-bound.md) strengthens this to
  \(c(K)\le 5\kappa(K)/24\) at determinant one, giving finiteness
  even with just the first three Taylor coefficients fixed.
  The [comparison with the LMO series](jones-conway-splice.md)
  bounds the crossing number from the double branched cover and
  gives finiteness for graph manifold integral homology spheres.
* **Detection in canonical genus at most two.** The
  [genus-two proof](jones-genus-two-cover.md) forces every
  diagram of a counterexample to have interlacement rank
  at least six. It combines the [block argument](jones-genus-two-blocks.md),
  an [affine classification of all Jones-one lengths](jones-genus-two.md)
  on the remaining graphs and cyclic subgroup certificates
  for double branched covers.
* **Detection through seven distinct crossing labels.**
  The [octahedron proof](jones-six-labels.md) and its
  [seven-label extension](jones-seven-labels.md) force a
  counterexample to have at least eight different nonzero
  interlacement rows in every diagram, even after geometric
  erasures. The number of crossings per row is unrestricted.
* **A sharp dimension theorem for twist families.** For a
  diagram of genus \(g\) with \(c\) crossings, a constant Jones
  family of dimension \(c-g\) in the antiparallel twist counts
  [consists entirely of unknots](jones-maximal-dimension.md).
  Its \(g\) equations come from successive cancellations of
  crossings with identical interlacement rows.
  When the moving labels span, a [cycle space test](jones-cycle-hyperplane.md)
  and a [fourth-root calculation](jones-maximal-parity.md) force
  [at least \(g+3\) equations among moving totals](jones-near-dimension.md).
* **A counterexample test for a single polynomial identity.**
  A Jones-one line of antiparallel twist totals that moves
  a spanning set of binary labels gives nontrivial knots at
  all but finitely many parameters. The [crossing circle
  theorem](jones-parallel-circles.md) also handles partial
  support by polynomial reductions. No line meeting the
  counterexample test is known here. A [reliability polynomial](jones-reliability.md)
  excludes spanning lines for braid diagrams at every width
  and for arbitrary diagrams up to genus two.
  In every genus [expanding at the sign character](jones-three-odd-components.md)
  rules out spanning lines whose odd rates miss at most
  two dimensions. An [exact order formula](jones-odd-tree.md)
  also handles trees of odd components of unbounded size
  under a condition on the vertex sums. A [spanning tree
  formula](jones-odd-cactus.md) adds cycles meeting at
  vertices with alternating squares along each cycle.
  The [two-terminal formula](jones-odd-networks.md) treats
  networks with arbitrary overlaps between cycles.
* **A decision procedure for each canonical genus bound.**
  The [unknot parameters](jones-unknot-loci.md) of any fixed
  twist family form an effective finite union of rational
  affine spaces on the integer lattice. Comparing with the
  Jones-one locus decides the question throughout the
  family. A finite generator argument covers every diagram
  up to a specified diagram genus. This is a paper algorithm,
  with no uniform stopping genus.
* **An exact binary reduction for all diagrams.** The
  [Seifert graph formula](jones-seifert-flow.md) uses an alternating
  form in dimension \(2g\) and at most \(6g-3\) signed totals
  for \(g>0\). Its support in independent weights is precisely
  the bridgeless edge sets. Two geometric erasures on the
  signed Gauss word suffice for detection if they leave
  interlacement rank at most four, by the genus-two proof.
  The [subspace expansion](jones-subspace.md)
  gives closed coefficients, a genus bound on isolated
  solutions and a necessary even multiplicity test for families.
  The [integral lift](jones-checkerboard-lift.md) gives the
  signed value at \(-1\) as a \(2g\)-row determinant from
  the crossing word alone. It yields local inequalities on
  twist lengths that also work for dependent labels.
  A [common divisor](jones-common-divisor.md) \(d\ge2\) of
  the totals gives \(d-1\) vanishing trace conditions for Jones
  one, or excludes determinant one outright if the opposite
  smoothing has more than one circle.
  [Two Laurent coefficients](jones-signed-flats.md) give tests
  for smaller divisors. For example, with all totals even,
  a single sign on one side of the interlacement graph and
  disjoint minimal dependencies on the other suffice in
  arbitrary genus. For overlapping dependencies the
  [fourth Jones moment](jones-four-moments.md) also gives
  detection when the negative paths in a positive tree are
  all at most as long as every positive path. With both
  signs on both sides, [squares along the edges of a graph](jones-square-detours.md)
  give a determinant bound and an expansion at one whose
  first possible correction is indexed by the shortest cycles.
  For a [cycle of squares](jones-cycle-squares.md) with arbitrary
  signed lengths a two-by-two matrix product gives the full
  polynomial and a necessary equality of two lengths for Jones one.
  The [path expansion](jones-cycle-arcs.md) rules out sufficiently
  long shortest paths, and gives determinant-one examples matching
  the first \(k\) derivatives at one with at most \(12k+8\) crossings.
  At [the fourth root of unity](jones-at-i.md), the imaginary
  part of the logarithmic derivative depends only on the graph
  of odd half-lengths. The block formulas cover trees, cycles,
  parallel paths and squares attached to cacti. A sharp
  congruence for arbitrary graphs uses cycles shorter than
  one and a half times the girth.
  For [polygon dissections](jones-polygon.md) the exact
  recursion on faces gives detection under either of two
  conditions on the dissection, with either sign at every vertex.
  A [second derivative formula](jones-polygon-second.md)
  forces exponentially long twists for a Jones-one candidate
  in the family where the first derivative cancels.
  [Independent labels](jones-independent-six.md) with nonzero
  signed totals rule out Jones one in genera one through six.
  A counterexample in this class requires
  [at least five labels of each sign](jones-independent-signs.md)
  at any positive genus and at least six of each through genus ten.
  For [positive semidefinite blocks](jones-independent-lattices.md)
  the genus must be at least eight plus the rank of the
  matrix between the signs, hence at least nine.
  If both are Gram matrices of integral vectors, the
  [sum of squares proof](jones-independent-squares.md)
  excludes determinant one in every genus. It gives the sharp
  bound \(|V_K(-1)|\ge2g+1\) whenever each absolute signed total
  dominates the same-sign degree in the inverse interlacement graph.
* **A determinant test without crossing-label hypotheses.**
  For a [symmetrized Seifert matrix](jones-seifert-squares.md)
  with nonzero diagonal and diagonal dominance within each
  sign, determinant one forces every component within a sign
  to be a pair attaining equality in the dominance condition.
  Excluding such pairs gives sharp lower bounds in every genus.
* **A sign bound for individual diagrams.** Every diagram of
  positive Seifert genus \(g\) with Jones one must have at least
  \(\lceil(g+1)/2\rceil\) crossings of each sign. The
  [single negative class theorem](jones-one-negative-class.md)
  raises this to \(g+1\) negative crossings for a counterexample
  with one negative class, and gives the lowest coefficient
  by counting shortest paths. For
  [classes in distinct cyclic blocks](jones-negative-blocks.md)
  the shortest cycles can be combined when their sites do
  not alternate on a shared circle. The remaining balanced
  case gives a sharp determinant bound under a local condition
  on trivalent vertices. A [junction of four blocks](jones-theta-gap.md)
  gives nontrivial knots of determinant one and diagram genus
  fourteen agreeing with the unknot through any prescribed
  degree at zero. [Removing leaf blocks](jones-block-contraction.md)
  computes the entire family with a single polynomial calculation.
  The
  [HOMFLY reconstruction](jones-homfly-lift.md) also makes
  Jones and HOMFLY detection equivalent for canonical genus
  at most two.
* **Extremal third derivative.** With two negative crossings
  and an even number \(p\ge4\) of positive crossings, the
  [minimum of the third Jones invariant](jones-two-negative-minimum.md)
  is \(p-p^2/2\). The equality classification gives the pretzel
  diagrams in Stoimenow's Conjecture 7.1.
  The [sharp comparison with the quadratic invariant](jones-sparse-negative.md)
  proves \(v_3\ge4v_2\) on positive diagrams. On a
  [connected interlacement graph](jones-positive-comparison.md)
  the sharp bound is \(v_3\ge8v_2-4\), with equality for every
  positive integer \(v_2\). When every negative
  crossing meets just two positive crossings and no negatives,
  this comparison extends with an explicit triangle correction.
  Jones one forces the cycle rank of the graph on pairs to
  be at most one more than its number of triangles on each
  connected summand.
  Without triangles, [Jones detects the unknot](jones-sparse-cycles.md).
  After erasures the two derivatives reduce each connected
  component to at most one cycle. A fourth-order calculation
  and a trace formula settle these graphs, with examples of
  exact order \(r\ge4\) at one using at most \(4r+3\) crossings.
  With [exactly one triangle](jones-sparse-triangle.md)
  the fifth coefficient is strictly negative when the first
  four vanish on a reduced connected summand. The
  [count of missed triples](jones-sparse-triangle.md#interlacing-positives-outside-the-pairs)
  bounds how many connected groups of extra positive
  crossings can meet the pairs.
  With [arbitrarily many edge-disjoint triangles](jones-many-triangles.md)
  the fourth and fifth coefficients together also exclude
  the upper cycle rank on a reduced connected summand
  with connected graph on pairs and outside components
  of size at most four.
  At the [lower cycle rank](jones-triangle-tree.md),
  also require each outside component with edges to meet
  just one pair. The first five coefficients then suffice
  through fourteen triangles, with an order-six example
  at fifteen. A single exceptional length is necessary
  to survive both tests. The remaining graph admits
  [exact summation over each branch](jones-triangle-tree.md#the-full-polynomial-of-a-tree-of-triangles).
  [Cutting at a vertex](jones-triangle-determinant.md)
  shows that determinant one permits at most two positive
  branch contributions to the fifth-order bound. This
  proves detection for all triangle counts under the
  same hypotheses.
  The [component argument](jones-pair-components.md)
  removes connectivity and allows a square of outside
  positives to join two pairs. The
  [overlap theorem](jones-overlapping-pairs.md)
  removes the remaining attachment restriction. Finally
  the [twin reduction](jones-pair-twins.md) removes
  the size bound on outside components. Thus **it
  suffices that no two triangles on pairs share an edge**.
  This test works before erasure. On a connected
  interlacement graph with at least one such triangle
  the sharp fourteen-triangle threshold still applies.
  The [partial 2-tree theorem](jones-partial-two-trees.md)
  proves detection and the same threshold whenever
  the graph on pairs has no \(K_4\) minor, allowing
  arbitrarily many triangles through an edge. The
  [block estimates](jones-two-tree-blocks.md)
  separate the contribution of each added triangle.
  A [five-entry recursion](jones-two-tree-blocks.md#summing-the-full-polynomial)
  gives the full polynomial for clique labels.
  The [forest neighborhood theorem](jones-forest-neighborhoods.md)
  subsumes both graph conditions. Every remaining
  counterexample in this sign class must contain a
  wheel on pairs, with a triangular rim allowed. The
  proof splits the rank into two incidence counts and
  bounds short paths through triangles by Fibonacci numbers.
  The [wheel block argument](jones-wheel-blocks.md)
  also handles independent triangles when every induced
  square has a hub and there are no induced pentagons.
  A more general test uses induced subgraph counts on
  four and five vertices. In a block with a triangle
  basis, the key is to allow a triangle step to reuse
  all three vertices. The [wheel count](jones-wheel-blocks.md#how-many-triangles-are-needed-with-a-wheel)
  bounds how many triangles are needed for cancellation
  through the fifth Jones coefficient. The
  [chord height proof](jones-chord-heights.md) removes both
  short cycle conditions when the triangles form a cycle basis.
  Integer heights bound the length of induced cycles by six.
  Plane parity limits the number of pentagons that can use
  the same pair of nonadjacent vertices. The
  [cycle edge argument](jones-cycle-edge.md) extends detection
  to a triangle basis on just the edges belonging to triangles.
  The [clique separator proof](jones-clique-separators.md)
  allows different tests on different pieces. With independent
  triangles the remaining case has one atom with an extra cycle,
  a wheel and every edge in a triangle. Its chord order must
  also satisfy a bipartiteness test. The
  [region theorem](jones-chord-period.md) identifies cycles
  modulo triangles with the bounded faces outside all chord
  triangles. With one such face the graph has cyclic levels
  with only periods 7 through 10 to study. For period ten,
  [nested angular intervals](jones-nested-pentagons.md) force
  two fixed vertices on each family of pentagons and give
  a strict coefficient bound. At period nine,
  [the common neighbors of a repeated pair](jones-period-nine.md)
  give the extra terms needed when three patterns use the same
  square. In the remaining periods seven and eight the
  [common level argument](jones-common-levels.md) forces every
  enclosing cycle through a single vertex. Splitting it gives
  a connected graph with a triangle basis. The
  [path estimates for one or two blocks](jones-independent-triangles.md)
  complete detection with independent triangles. The
  [checker](../scripts/jones-independent-triangles.py) gives
  classical diagrams realizing all five cases. The
  [two-obstruction theorem](jones-triangle-obstructions.md)
  shows that any remaining counterexample in this sign class
  must have a four-clique or an induced octahedron on the pairs.
  The [degree bound](jones-pair-degree.md) and a fourth-order
  calculation exclude the four-clique as the whole graph on
  pairs. This proves detection with at most four distinct negative
  neighborhoods. For [the octahedron itself](jones-pair-octahedron.md)
  interpolation at roots of unity and the rank of a chain of
  twins give a strict degree bound for arbitrary outside positives.
  For [complete graphs of any size](jones-complete-pairs.md)
  with mutually noninterlacing outside positives, a fourth-moment
  estimate gives a negative fifth coefficient when the second
  and third vanish and there are at least three pairs.
  The [leaf recursion](jones-complete-trees.md) allows trees
  at the vertices of the complete graph, including arbitrarily
  long chains of interlacing outside positives.
  The [positive real zero test](jones-clique-bouquets.md)
  works on trees of cliques of size at most four with
  mutually noninterlacing outside positives on clique supports.
  Combining it with the top powers gives detection whenever
  the cliques all meet at one vertex.
  At the opposite end of the polynomial, [nested supports](jones-nested-cliques.md)
  and [overlaps along forests](jones-clique-support-forests.md)
  allow arbitrarily large cliques attached at different vertices.
* **Ordinary knots with knotted parallel pairs.**
  [The insertion formula](jones-parallel-curvature.md) gives
  detection in tangle trees with arbitrarily many such pairs
  under two low-order tests on each companion. For any
  determinant-one knot the interactions between marked pairs
  are controlled by [one symmetric integral matrix](jones-marked-determinants.md).
  Its principal minors give every marked resolution at minus one.
* **Ribbon knots.** A knot summed with its mirror reduces detection
  to [a star of disks and bands](jones-ribbon-cycles.md). The first
  possible Jones difference is a sum on directed cycles. Changing
  the order of the bands can isolate individual products while
  preserving the Alexander polynomial. The original order can have
  cancellations and self-piercings require more than the linear term.
  The [graph on individual piercings](jones-ribbon-cuts.md) avoids
  loops, introducing a second kind of two-cycle.
* **A graph counterexample criterion.** A nonsplit
  [handcuff graph](jones-handcuff.md) with vanishing bracket in
  color two would give nontrivial Jones-one ribbon knots with
  Alexander polynomial one. Its two loops must have linking number
  zero. The [Gaussian test](jones-handcuff-gaussian.md) excludes
  every arborescent exterior tangle. It gives a sufficient inequality
  for more general tangles as well.
  A fixed two-string tangle has
  [at most one zero slope](jones-handcuff-unique.md), located
  by a Euclidean descent and tested from a
  [diagram](../scripts/jones-handcuff-tangle.py).
  For the [parallel of a knotted arc](jones-handcuff-parallel.md)
  the entire family reduces to one identity involving the
  normalized colored Jones polynomials in dimensions 3 and 5.
  No nontrivial semi-adequate companion satisfies it.
  Even [varying a second rational attachment](jones-handcuff-attachments.md)
  leaves finitely many slopes up to translation for unit first
  Gaussian coordinate, except for a projective integer twist.
  This excludes all nontrivial adequate companions in that family.
  No nonsplit zero has been found here.
* **Arbitrary knots.** The [Torelli normal form](jones-torelli.md)
  puts every determinant-one knot with at most \(m\) bridges on two
  fixed elementary matchings, using the braid Torelli group on
  \(2m-1\) ends. It preserves the bridge bound. One may use products
  of conjugates of squared full twists on three and five ends.
  At three bridges only triples are needed. Both signs and
  arbitrarily many different conjugators have to be allowed.
* **A fixed tangle target.** Fix any rational \(m\)-string tangle
  \(R\), \(m\ge2\). Detection is [equivalent](jones-rational-tangle-detection.md)
  to recognizing \(R\) among **all** tangles by its bracket up
  to a signed monomial. Any failure yields a counterexample at
  any prescribed rotational period \(n>1\) using a fixed list of
  \(m(m-1)\) closures. Restricting the competing tangles to rational
  ones gives a smaller problem.
* **A possible disproof.** A noncentral braid acting by a scalar
  on [one specified Jones block](jones-rational-kernel.md) at any
  width \(N\ge4\) would give counterexamples through rational
  tangles. Use one free end for odd \(N\) and two for even \(N\).
  The converse implication from a knot counterexample to a braid
  kernel element is not established in general.

## One coefficient on six ends

The [six-end reduction](jones-zero-through.md) gives a concrete
way to pursue a disproof. Write a rational three-string tangle
as a boundary braid applied to a crossingless matching. Use three
top and three bottom ends. Compute just the coefficient \(a\)
of the matching with three straight through strands.

* If \(a=0\) and the top three meridians generate a subgroup
  of rank **three** in the tangle exterior, the construction
  gives nontrivial Jones-one knots. The [rank algorithm](jones-periodic-face-rank.md)
  uses folding in a free group. The [bridge twist version](jones-triple-twist.md#one-twist-on-an-unknot-bridge-sphere)
  would even give ordinary three-bridge counterexamples.
* Proving the rank is always **two** when \(a=0\) would establish
  projective bracket injectivity for rational three-string tangles
  and detection for their cyclic closures at every period \(n\ge4\).
  This implication is still open. In a [four-moving-end class](jones-periodic-four-ends.md)
  the corresponding question is equivalent to four-strand Burau
  faithfulness.
* For [one rational side attachment](jones-periodic-rational-side.md)
  and for [arbitrary words in a side crossing and a triple twist](jones-periodic-side-words.md),
  detection holds at **every** period greater than one.

Test an input in execution order with the following commands.
The first tests the coefficient and face, even when the ordinary
closure is disconnected. The second computes all proper periods.

~~~sh
python3 -S scripts/jones-periodic-three.py --face --start 12 4 3 4
python3 -S scripts/jones-periodic-three.py --start 12 3 2 -3 -2
~~~

## Why one period can control the base

A radial cut of an annular knot gives a tangle. Stacking \(n\)
copies and closing is its cyclic lift. Bracket block traces of
the \(n\)-th powers give the [annular bracket](jones-periodic-traces.md#the-annular-trace).
The core polynomial is just \(z\), one essential circle.

| Hypothesis on a Jones-one lift | What follows |
|---|---|
| Any proper period | [Winding congruences](jones-periodic-annulus.md) exclude even winding and all ordinary proper braid powers at even width. |
| Three intersections | The [prime weight proof](jones-periodic-three-weight.md) gives the core polynomial for all lifts as soon as \(n\ge4\). The set of proper Jones-one knot periods can only be empty, \(\{2\}\), \(\{3\}\), or all. Formal scalar solutions exist at two and three. |
| Odd width \(2r+1\) | The [annular determinant norm](jones-annular-determinant.md) gives all quotient determinants and a polynomial identity at \(t=-1\). Core specialization forces the block powers to stabilize after \(r\) copies for \(r\ge1\). |
| One geometrically through string after \(h\) layers | A [matrix of ordinary linking numbers](jones-annular-linking.md) determines the first possible correction to the simple eigenvalue at every period \(hk\). Nonzero moments can force a single candidate without any spectral rank bound. |
| Ribbon knots from triple twists along a directed graph | The [cycle test](jones-annular-cycles.md) detects every proper repetition with just one simple cycle with nonzero edge sums. The [test at minus one](jones-cycle-determinant.md) allows any cyclic graph for even powers of the same sign. |
| Few nonzero eigenvalues | The [prime power extension](jones-periodic-sparse-spectra.md) recovers the full base spectra if some prime power divisor of \(n\ge4\) exceeds \(r\). Even in the gaps, [two copies](jones-periodic-content.md#one-candidate-from-two-copies) give at most one candidate period above the active indices outside the core case. |
| Arbitrary odd width, sufficiently long period | The [Wronskian argument](jones-periodic-traces.md) forces the lift's entire annular bracket to be the core polynomial. A separate divisibility criterion forces the base spectra. |

The [disk argument](jones-periodic-traces.md#repeated-tangles-and-annular-jones-detection)
shows why the missing geometric step matters. A trivial proper
lift forces the pattern to be an actual core. A noncore pattern
whose block spectra equal those of a core would disprove detection.

## Allowing braids between layers

At width three, write \(M\) for the other bracket block, a
two-by-two matrix.

* If \(a=0\), [all closing braids](jones-zero-through-closures.md)
  giving Jones one can be found from four Laurent coefficients.
  With \(\det M\ne0\) one successful braid would suffice for a
  disproof by varying the central power. The [power bound](jones-zero-through-powers.md)
  permits a different braid at every repetition. These tests
  exclude the clipped five-braid commutator examples in those notes.
* If also \(\det M=0\) and the reflected double has the pairing
  of a matching, the [Farey graph calculation](jones-rank-one-farey.md)
  separates every gap independently in a stack. The single-braid
  case would force a nontriviality certificate upon repetition.
  The example obtained from Lee's matrix realizes the algebraic
  case only. A [short group argument](jones-burau-deviating-rank.md)
  concerns the rank of Lee's deviating subgroup.
* If \(a\ne0\) but \(a\) vanishes at **Jones variable \(t=-1\)**,
  [six tests on one copy](jones-singular-powers.md) decide if
  powers with a free closing braid can be unbounded. The double
  pairing excludes the unbounded case for rational tangles.
* If the [same braid goes into every gap](jones-periodic-gap.md),
  with \(a\ne0\), only periods two and three can work. Each
  solution set is a finite union of points and lines. At three
  a line for a rational tangle would already give a projective
  bracket collision. The proof uses a cubic over a function field.
* At every odd width at least three, a [stack of eight layers](jones-one-through-stacks.md)
  with one geometrically through string and incompressible faces
  gives a nontrivial knot whenever connected, with arbitrary
  braids in the gaps. The layers need not repeat.

## Words of twists and ordinary braids

The [twist locus algorithm](jones-twist-loci.md) gives all
Jones-one exponent tuples on a **fixed** template of full twists
as a finite union of integral affine lattices. It does not bound
template length. At the crossings of any knot diagram the
[symmetric matrix](jones-crossing-rank.md) has rank twice
the genus of the diagram's Seifert surface. For antiparallel
twists every solution lattice has codimension at least that
genus, with a stronger bound depending on signature.
At six ends the [two-circle length theorem](jones-two-triple-length.md)
does so for arbitrary words in squared twists about two circles
with distinct partitions, except when every word works.
The [orbit descent](jones-two-triple-orbit.md) treats the
coefficient-zero and stabilizer questions even for single twists.

Further tests use [one sign on a bracket ray](jones-positive-boundary-twists.md),
[additive derivatives](jones-triple-product.md), [returns to a fixed triple](jones-triple-returns.md),
and [large twists at arbitrary width](jones-width-shell.md).
The return theorem detects all nonidentity elements in a free
subgroup that normally generates the relevant three-bridge group.
The closing polynomial can change under conjugation, so normal
generation alone does not suffice.

For ordinary braids see the [four-strand guide](four-strand-run-guide.md),
[full-twisted powers](jones-large-twisted-powers.md), and
[several repeated pieces](jones-repeated-pieces.md).
The four-strand results include the [half-twist centralizer](four-strand-centralizer.md),
[parabolic windows](four-strand-parabolic-window.md),
[separated indices](four-strand-parabolic-gaps.md), and
[arbitrary triple twists before a signed Coxeter word](four-strand-triple-coxeter.md).

## Verification boundary

The Lean modules prove specific algebraic steps. For example
[prime weights](../Proofs/JonesPeriodicWeight.lean) checks the
contradictions after reduction, [two signatures](../Proofs/JonesSingularNorm.lean)
checks the norm inequality, and [annular winding](../Proofs/JonesAnnularWinding.lean)
checks the integer congruence argument. The linked notes specify
the remaining inputs. None is a Comparator proof of the general
statement.

These short exact checks use fixed examples and require only
Python's standard library.

~~~sh
python3 -S scripts/jones-periodic-three.py --self-test
python3 -S scripts/jones-annular-determinant.py --self-test
python3 -S scripts/jones-rank-one-farey.py --self-test
python3 -S scripts/jones-singular-powers.py --self-test
python3 -S scripts/jones-zero-through-powers.py
~~~
