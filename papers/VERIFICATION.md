# What Lean verifies in the arborescent paper

[Working draft](../output/pdf/jones-arborescent.pdf) · [Source](jones-arborescent.tex) · [Examples and PDF build](README.md)

**For every marked Conway presentation, Lean proves that the oriented
state sum equals 1 if and only if the embedded link is ambiently isotopic
to a great circle in the round three-sphere.** The expressions may have
arbitrary depth. The identity test is independent of the presentation.
Lean also proves the sharp crossing bound with equality characterized
by connected sums of \(T(3,5)\) and its mirror. The crossing number
minimizes over all transverse spherical projections in the ambient
isotopy class. Parts of the manifold statements of Theorems A–D
still require paper arguments.

* [`Screen.Projection.invariant`](../topology/ArborescentTopology/AmbientJones.lean)
  proves coefficientwise equality for any two such projections of ambiently
  isotopic embedded circles. `HasProjection.jones` gives existence and
  uniqueness of the coefficient function for every circle with a projection.
  Neither theorem requires a Conway presentation.
* [`Screen.coefficient_invariant`](../topology/ArborescentTopology/ConwayJones.lean)
  identifies the coefficients of any two connected Conway presentations of
  ambiently isotopic knots. `family_jones` and `family_crossings` prove the
  Section 8 Jones calculation and \(7n+6\le c(K_{n,n})\le 11(n+1)\)
  for every positive \(n\).

* [`Screen.ArborescentKnot.sharp`](../topology/ArborescentTopology/IntrinsicJones.lean)
  gives Theorem A for a knot admitting a Conway presentation and any
  Laurent list representing its intrinsic Jones coefficients. The same
  file proves detection and characterizes curvature 48.
  [IntrinsicBounds](../topology/ArborescentTopology/IntrinsicBounds.lean)
  gives finiteness for bounded curvature or fixed jets at determinant one,
  and a remainder with a crossing bound controlled by the crossing deficit.
* [`Screen.prime_examples`](../topology/ArborescentTopology/IntrinsicExamples.lean)
  proves the prime family has \(n+1\) distinct Jones polynomials with the
  same Taylor coefficients \(1,0,-144n\) at \(-1\). `example_covers`
  proves irreducibility, the product tree description, trivial
  abelianized fundamental group and existence of a tensor computation
  giving \(n\) for any standard cover. Identification of that tensor
  value with the connected LMO coefficient is still a paper argument.

* [`Diagram.AtOne.jones_one_iff`](../topology/ArborescentTopology/JonesOneIff.lean)
  proves both directions without a connectivity assumption. The parity
  check forces a single cycle in the forward direction. In the converse,
  simple connectivity of the cover forces a trivial reduction. The
  bracket is then a signed monomial. [OrientedFirst](../topology/ArborescentTopology/OrientedFirst.lean)
  proves that the oriented polynomial of a single cycle has value 1 and
  derivative zero at 1, fixing the sign and exponent.
* [`Diagram.AtOne.marked_one_iff`](../topology/ArborescentTopology/PlacedCriteria.lean)
  works directly with the original expressions, arbitrary placements and
  the writhe of the crossing diagram. `moves_iff` also proves that the
  ambient unknot condition is equivalent to existence of a
  `Raw.Moves.Circle` derivation.

* [`Diagram.Presentation.detects`](../topology/ArborescentTopology/Presented.lean)
  starts with a connected subset of the round three-sphere and a Conway
  diagram ambiently isotopic to it. If the diagram's oriented state sum
  equals 1, the subset is ambiently isotopic to the great circle.
  `Presentation.gap` and `Presentation.below` give the curvature gap
  and its contrapositive for determinant one.
* [`Diagram.detects`](../topology/ArborescentTopology/Normalized.lean)
  and `Diagram.gap` use the oriented state sum in \(t\) on a single
  cycle. There is no input framing in these results.
* [`Diagram.jones_one`](../topology/ArborescentTopology/StateSum.lean)
  starts from the Kauffman state sum of crossing balls, using actual
  connected components of subsets of the round three-sphere. It works
  with any integer framing. `Diagram.nontrivial_gap` gives the curvature
  bound from these coefficients and the determinant condition.
* [`Three.arborescent_jones_one`](../topology/ArborescentTopology/Detection.lean)
  takes coefficientwise equality to 1, a framing integer and two
  [placements](../topology/ArborescentTopology/Placed.lean). It uses
  the concrete [horizontal sum](../topology/ArborescentTopology/Joining.lean)
  and the reflected numerator pairing. `realized_jones_one` also
  constructs placements. `signed_monomial` needs only a signed
  monomial for the unnormalized bracket. `nontrivial_gap` proves
  \(\kappa\ge48\) if the input coefficients give determinant one
  and the placed closure is not ambiently unknotted.
* [`Three.rational_jones_one`](../topology/ArborescentTopology/RationalClosure.lean)
  takes the same coefficient equality as `Raw.Moves.jones_one` below
  and requires both expressions to be rational boxes. Its target is an
  isotopy of the round three-sphere. In fact `Three.rational_determinant`
  needs only the matching coefficient expansion and \(V(-1)=\pm1\).
* [`Raw.Moves.jones_one`](../Proofs/ConwayCircle.lean) starts with
  two expressions, a framing integer and coefficientwise equality to 1.
  Its output is a derivation ending at the crossingless circle.
* [`Raw.main`](../Proofs/ConwayMain.lean) starts with the coefficient
  list in \(t\), its equality to the bracket after substitution, and
  the condition \(V(-1)=\pm1\). It returns a reduction trace, a marked
  picture, both score comparisons, the equality and level-one
  classifications, the drawing words and the remainder estimates.
* [`Screen.global_bound`](../topology/ArborescentTopology/ProjectionTheorem.lean)
  proves \(24c\le5\kappa\) for the minimum spherical projection count
  of any connected knot with a Conway presentation whose oriented
  state sum gives determinant one. It gives the necessary tree
  condition for equality, the curvature gap for a nontrivial knot
  and \(2c\le63L\) for the tree level.
* [Torus235](../topology/ArborescentTopology/Torus235.lean) proves that a
  presented knot has determinant one and curvature 48 exactly when it
  is \(T(3,5)\) up to mirror. [TorusEquality](../topology/ArborescentTopology/TorusEquality.lean)
  proves the sharp crossing bound with equality precisely for sums of
  these torus knots. The torus knot is defined by a homeomorphism of
  pairs with the explicit curve of winding numbers 3 and 5. The summands
  need no diagrams, and each summing sphere uses collared ball charts.
* [SeriesPrime](../topology/ArborescentTopology/SeriesPrime.lean)
  proves primeness of every Section 8 example. In every collared
  decomposition into two balls, one of the two arcs is ambiently
  isotopic to a diameter relative to the boundary of its ball.
  The summands need no presentations.
* [ProjectionSharp](../topology/ArborescentTopology/ProjectionSharp.lean)
  proves that \(24c(K)=5\kappa\) holds exactly for the signed sums
  of the extremal pretzels, including the empty sum. This uses all
  spherical projections in the definition of `Screen.Projection`
  over all ambient isotopes. The equality is also equivalent to
  \(\kappa=48L\) for the traced tensor value in `Direct.projection_comparison`.
* [SharpMinimum](../topology/ArborescentTopology/SharpMinimum.lean)
  proves both directions of equality when minimizing over **all Conway
  presentations** of the embedded knot. The minimum is \(10n\) for an
  \(n\)-fold signed sum. [RationalDepth](../topology/ArborescentTopology/RationalDepth.lean)
  and [Depth235](../topology/ArborescentTopology/Depth235.lean) bound the
  shear cost of each rational triple by the subtractive Euclidean algorithm.
  [Budgeted](../topology/ArborescentTopology/Budgeted.lean) constructs
  reductions using economical integral windings.
  [ConwayMinimum](../topology/ArborescentTopology/ConwayMinimum.lean)
  proves that removing any attainable number \(i\) of signed factors
  from a unit diagram can save at least \(10i\) tiles.
* [ProjectionHeight](../topology/ArborescentTopology/ProjectionHeight.lean)
  puts a link with an arbitrary crossing-free projection on an
  equatorial sphere using a homogeneous shear.
  [HemisphereLift](../topology/ArborescentTopology/HemisphereLift.lean)
  lifts the radial paths through the branch complement.
  [EquatorialCover](../topology/ArborescentTopology/EquatorialCover.lean)
  proves simple connectivity of any compact Hausdorff standard double
  branched over a connected equatorial set.
  [ProjectionZero](../topology/ArborescentTopology/ProjectionZero.lean)
  concludes that the unrestricted minimum crossing number of a connected
  presented knot is zero exactly for the unknot.
* [`Screen.HasProjection.generators`](../topology/ArborescentTopology/ProjectionGenerators.lean)
  proves that any projection of a knot with \(c>0\) crossings gives
  \(c-1\) generators for the fundamental group of its standard double.
  This applies to projections of arbitrary ambient isotopes. The same
  file proves \(c(K)\ge 3\) for any nontrivial determinant-one knot with
  a Conway presentation.
* [ProjectionRank](../topology/ArborescentTopology/ProjectionRank.lean)
  proves \(2n+1\le c(K)\) if the determinant is one and there are
  \(n>0\) nonempty components in the reduced forest. For signed sums
  the rank of the double is exactly \(2n\).
* [DoubleRankBound](../topology/ArborescentTopology/DoubleRankBound.lean)
  improves the lower bound to \(4n+1\) for the same nonempty components.
* [SeifertRank](../topology/ArborescentTopology/SeifertRank.lean)
  bounds the rank of the double by \(s-1\), where \(s\) counts the
  cycles in the oriented smoothing of an arbitrary projection.
  [SumSeifert](../topology/ArborescentTopology/SumSeifert.lean)
  gives \(s\ge 2n+1\) for every projection of an ambient isotope of
  a signed sum with \(n>0\).
* [AffineLower](../topology/ArborescentTopology/AffineLower.lean) and
  [AffineSystem](../topology/ArborescentTopology/AffineSystem.lean)
  give \(d+2n\le c(K)\) when the complement group acts by affine
  transformations with nonzero exponent and translations spanning
  dimension \(d\).
* [EightFactor](../topology/ArborescentTopology/EightFactor.lean)
  proves that either signed extremal factor has unrestricted
  minimum crossing number **exactly ten**.
* [SignedDimension](../topology/ArborescentTopology/SignedDimension.lean)
  constructs the representation in dimension \(8n\) for every signed
  sum and proves \(10n\le c\) for every projection even without a
  Conway presentation. For a presented sum, `BallFactors.ten`
  gives the exact minimum \(c(K)=10n\).
* [`Extremal.equality`](../topology/ArborescentTopology/SignedFactors.lean)
  gives the signed pretzel decomposition at either lower equality.
  [`Trimming.stability`](../topology/ArborescentTopology/Stability.lean)
  gives a connected embedded remainder bounded by both deficits.
* [`Redraw.diagram_bound`](../topology/ArborescentTopology/ForestDraw.lean)
  carries the reduction through the original embedded tangles. It
  bounds the sum of crossing ball counts of the capped pieces obtained
  by vertical cuts. With no vertical cut it produces a single diagram
  of the original knot up to ambient isotopy.
* [`Geometry.marked_bound`](../topology/ArborescentTopology/Steps.lean)
  carries these data through actual homeomorphisms of the collared
  spaces. It verifies one transverse crossing for each shear in the
  chosen words. The total is a count of the local contributions.
* [`Branched.constructed`](../topology/ArborescentTopology/AllCovers.lean)
  builds a connected compact Hausdorff space over the round sphere
  for every Conway presentation. There are two sheets off the knot
  and one point over each point of the knot.
* [`Graph.CutSystem.branch`](../topology/ArborescentTopology/CutRealization.lean)
  starts from torus gluings and trivial abelianized fundamental group.
  It derives a determinant-one knot presentation of the space with a
  diagram of at most 63/2 times the traced tensor level in crossings.
* [`Alexander.diagram_splice`](../topology/ArborescentTopology/AlexanderSplice.lean)
  identifies the curvature correction for an arborescent diagram cut
  with 288 times the product of the Alexander coefficients of the
  actual exterior groups.
* [`Catalogue.finite_level`](../Proofs/ConwayForest.lean) and
  [`LMO.finite_connected`](../Proofs/ConwayConnected.lean) give a
  finite list of ordered marked forests for each sublevel set.
* [`Raw.Splice.arbitrary`](../Proofs/ConwayRawSplice.lean) constructs
  both caps and charts at an arbitrary integral unit cut. The conclusion
  about the splice uses the geometric filling data specified in `Data`.

None of these conclusions is `Jones.IsUnknot` in
[`Statement.lean`](../Statement.lean), which requires Markov equivalence
of braids. The [general challenge](../Challenge.lean) is separate.

## Reproduction

Run `bash scripts/check-arborescent` from the repository root with the
[pinned Lean](../lean-toolchain). The [script](../scripts/check-arborescent)
uses only Lean's standard distribution. It compiles 73 modules on first
use, then rebuilds files whose source, imports or toolchain have changed.
It leaves the main Lake build alone. On every run it checks the number
of reports and the transitive axiom dependencies of 303 named statements.
The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`.
In particular, `sorryAx` and additional postulates fail the check.
The generated files are `.lake/arborescent/PaperAudit.lean` and
`.lake/arborescent/axioms.txt`.

Run `bash scripts/check-topology` from the same directory for the geometric
proofs. This [second script](../scripts/check-topology) builds the
[separate Lake package](../topology/lakefile.toml), which imports the
original Lean modules and [pins Mathlib](../topology/lake-manifest.json)
to v4.36.0. On a fresh checkout Lake needs the pinned dependencies.
The same axiom check covers 6819 geometric declarations. The report is
`topology/.lake/topology-axioms.txt`.

A dependency audit cannot tell whether a statement has the right hypotheses.
Start by reading the definitions and the types of the statements above.
Most names below are in `Jones.Arborescent`. The two older tangle files use
`Jones.TL₂.SecondOrder`.

## From a Laurent polynomial to a marked drawing

1. **Input and bracket.** An [`Expr`](../Proofs/ConwayExpression.lean)
   starts from a horizontal matching. The constructors are a quarter
   turn, either half twist, and horizontal sum. Take the numerator of
   the sum of two arbitrary expressions. [`Laurent.bracket`](../Proofs/ConwayBracket.lean)
   uses \((A^{-1},A)\), \((A,A^{-1})\), and the loop
   \(-A^2-A^{-2}\). [`Laurent.coeff`](../Proofs/ConwayLaurent.lean)
   sums all contributions to a coefficient, including cancellations.
   [`Laurent.Good`](../Proofs/ConwayLaurentPhase.lean) tracks the
   exponent residue and the exponential phase through every operation.
   [`Represents.invariants`](../Proofs/ConwayCoefficients.lean)
   identifies the determinant up to sign and the curvature computed
   directly from the three signed moments in \(t\).
   [`Laurent.raw_comparison`](../Proofs/ConwayFraming.lean) supplies a
   compatible framing and expansion when none is specified. The
   oriented diagram calculation below makes a specific choice.
2. **Caps and estimates.** The [signed rational orbit](../Proofs/ConwayOrbit.lean)
   is closed under every generator. The [integrality proof](../Proofs/ConwayPhaseLattice.lean)
   and [cut identity](../Proofs/ConwayRawCut.lean) work before normalizing
   the constant columns. [Support](../Proofs/ConwaySupport.lean) and
   [Euclidean descent](../Proofs/ConwayDescent.lean) now supply the
   witnesses used in the ordinary estimate. [Integral slots](../Proofs/ConwayIntegralSlots.lean)
   and the [signed \(2,3,q\) family](../Proofs/ConwayRawExceptional.lean)
   handle the other cases. [`Raw.computed_cap`](../Proofs/ConwayRawTriple.lean)
   takes three rational columns and a unit closure. It constructs the
   triple estimate. [`Raw.evaluate`](../Proofs/ConwayRawDetect.lean)
   also proves both comparisons directly for unreduced expressions
   with a rational partner, using [`node_score`](../Proofs/ConwayRawNode.lean).
3. **Reduction and assembly.** [`expose`](../Proofs/ConwayReroot.lean)
   finds a small leaf, a terminal pair, a triple or an internal edge.
   [`absorb` and `separate`](../Proofs/ConwayPrune.lean) verify the
   change in curvature and the determinant conditions. The number of
   sums decreases on every recursive call. [`Built`](../Proofs/ConwayPorts.lean)
   records the original matrix of each internal edge, with translation
   indexed by its address. [`produce`](../Proofs/ConwayProduce.lean)
   constructs the two sides. [`assemble`](../Proofs/ConwayRawCrossing.lean)
   returns the picture and its association to the input. The quantified
   translations allow all choices. Identifying which translations come
   from the original marked balls is a geometric step.
4. **Exact detection in this calculus.** Read [`Move`](../Proofs/ConwayMoves.lean),
   [`Root`](../Proofs/ConwayReroot.lean) and [`Circle`](../Proofs/ConwayCircle.lean).
   The rational base case is proved by word reduction. No move tests a
   slope, determinant or polynomial. The unique terminal pair consists
   of a horizontal and a vertical matching. [Convolution](../Proofs/ConwayConvolution.lean)
   and [`Move.action`](../Proofs/ConwayMoveAction.lean) check the converse
   on all coefficients. [`Moves.exact_result`](../Proofs/ConwayExact.lean)
   proves equivalence of a circle derivation, a signed monomial bracket,
   determinant one with zero curvature, and determinant one with
   curvature below 48. In particular it works for arbitrary depth
   and either hand of every crossing.
5. **Independent coefficient calculation.** [`LMO.fox_all`](../Proofs/ConwayAnnulus.lean)
   computes the centred Fox sums for all positive first windings.
   [`LMO.connected`](../Proofs/ConwayConnected.lean) uses just the
   three winding numbers at each node, the wheel contraction and the
   successive splice pairings. It does not read a Jones coefficient or
   the stored vertex level. `connected_eq` identifies its value with
   the integral recursive level. [`Examples.lower_sharp` and `Good.upper`](../Proofs/ConwaySharp.lean)
   give the \(2,3,5\) example with \((L,\kappa)=(1,48)\) and the
   Section 8 construction with \((L,\kappa)=(n,288n)\) for any
   nonempty list of \(n\) hands.
6. **Finite sets.** For a drawing of cost \(d\), the
   [matrix bound](../Proofs/ConwayCatalogue.lean) is \(2^d\), even
   with arbitrarily many free turns. Its [encoding](../Proofs/ConwayFinite.lean)
   has length at most \(12d\). [`Catalogue.recover`](../Proofs/ConwayForest.lean)
   proves that the code determines the forest, including all shifted
   leaf slopes, ordered branches, edge matrices and translation bits.
   Empty components and parentheses between summands are discarded.
   Theorems `finite_level`, `finite_jones` and `finite_stable` produce
   finite lists without running the enumeration.
7. **Section 8 for every positive integer.** The
   [specialization rules](../Proofs/ConwaySpecialize.lean) and
   [factorization](../Proofs/ConwayMultiplicity.lean) derive the
   cleared polynomial formula from the two actual crossing words for
   each nonzero rational \(A\). The framing in
   [`FamilyPoly.writhe`](../Proofs/ConwayDistinct.lean) cancels the
   denominator monomials. The special value \(A=2\) separates the
   \(n+1\) hand counts by strict growth of a squared factor.
   [`represent`](../Proofs/ConwayGrade.lean) verifies conversion to
   the variable \(t\). [`multiplicity`](../Proofs/ConwayFamilyJets.lean)
   proves the signed moments \(1,0,-288n\), distinctness, input cost
   \(11(n+1)\), and model level \(n\) together for the same lists.
   The [endpoint calculation](../Proofs/ConwayEnds.lean) starts from
   [one summand](../Proofs/ConwayFirstEnds.lean) and proves exact
   [span \(7n+6\)](../Proofs/ConwaySpan.lean) at \(p=n\). This last
   argument verifies the two nonzero coefficients and vanishing
   outside the interval directly.
   [`Series.computed`](../topology/ArborescentTopology/Series.lean)
   identifies the chosen framing with the signed crossing count
   for every sequence of hands. [`Series.family`](../topology/ArborescentTopology/SeriesKnots.lean)
   proves the circle embeddings, crossing ball counts, signed moments,
   distinct oriented state sums and the span assertion.
   [ConwayJones](../topology/ArborescentTopology/ConwayJones.lean)
   identifies these state sums with the projection-independent knot
   invariant and proves the crossing bound for a minimum projection.
   [SeriesSeparation](../topology/ArborescentTopology/SeriesSeparation.lean)
   independently proves that the \(n+1\) knots at each fixed \(n>0\)
   are pairwise distinct even up to mirror. Their standard double
   covers have pairwise nonisomorphic fundamental groups.

   [DirectCover](../topology/ArborescentTopology/DirectCover.lean)
   realizes each twist as a change of boundary chart and proves agreement
   with the crossing diagram on the whole boundary of the cover.
   [DirectFilling](../topology/ArborescentTopology/DirectFilling.lean)
   proves the two capped covers are three-spheres.
   [SphereExterior](../topology/ArborescentTopology/SphereExterior.lean)
   identifies each space with the exterior of an embedded solid torus
   in that sphere and gives the full gluing coordinates.
   [MeridionalAnnuli](../topology/ArborescentTopology/MeridionalAnnuli.lean)
   constructs meridian disks for every circular slice of both attaching
   annuli. Each disk meets the filling core exactly at its centre.
   [Direct.family_cover](../topology/ArborescentTopology/SeriesCover.lean)
   constructs the standard branched cover of the same embedded knot,
   with a tree of products, manifold charts, trivial abelianized
   fundamental group and a standard splice along the specified torus.
   The two intrinsic Alexander coefficients are \(n\) and 1. The
   tensor splice calculation and the traced forest both give \(n\).
   Identifying this with an independently defined LMO invariant
   remains open in Lean.

   [BlockBall](../topology/ArborescentTopology/BlockBall.lean)
   identifies a cylinder, its boundary and its core arc with a round
   ball, its sphere and a diameter. [HalfTube](../topology/ArborescentTopology/HalfTube.lean)
   cuts the filling torus into two such cylinders.
   [RestoreBall](../topology/ArborescentTopology/RestoreBall.lean)
   recovers the summand pairs by gluing back balls along the annulus
   and its two end disks. [SphereSum](../topology/ArborescentTopology/SphereSum.lean)
   identifies the gluing of the punctured pairs with the filled sum
   and its core. [SeriesSum](../topology/ArborescentTopology/SeriesSum.lean)
   proves the resulting sphere meets the knot in exactly two points
   and iterates the construction for every list of hands.
   [PartnerCap](../topology/ArborescentTopology/PartnerCap.lean) removes
   the three turns on the partner without changing the core knot.
   These statements use embedded pairs in the round sphere, without
   a choice of orientation for the sphere.

   [FibreExtension](../topology/ArborescentTopology/FibreExtension.lean)
   extends a change of angular coordinates across a solid torus when
   it respects the meridian circles. [HandFilling](../topology/ArborescentTopology/HandFilling.lean)
   undoes the six twists and the turn in each hand while preserving
   the core knot. [SplitFibre](../topology/ArborescentTopology/SplitFibre.lean)
   divides every meridian disk into two halves. [ExtendSector](../topology/ArborescentTopology/ExtendSector.lean)
   uses a collar to absorb each half into an adjacent piece, and
   [FibreHalves](../topology/ArborescentTopology/FibreHalves.lean)
   verifies that the enlarged pieces meet along the prescribed torus.
   [BoxAxes](../topology/ArborescentTopology/BoxAxes.lean) computes both
   longitude coordinates on it. [FibreKnot](../topology/ArborescentTopology/FibreKnot.lean)
   carries the core by a homeomorphism of the ambient three-sphere to
   the curve with angles \((pt,qt)\) on the boundary torus of the
   product of two disks. Here \(p,q\) are the two rational denominators.
   For both hands this gives \((2,3)\). [Direct.family_manifold](../topology/ArborescentTopology/TrefoilSplice.lean)
   proves every compact Hausdorff standard cover in the family is a
   splice of a trefoil with a connected sum of \(n\) trefoils, allowing
   mirrors. [Direct.family_group](../topology/ArborescentTopology/SeriesIncompressible.lean)
   proves the splice torus injects on the full fundamental group. The
   group contains a copy of \(\mathbb Z^2\) and has trivial abelianization.
   `Direct.family_nontrivial` rules out an ambient unknot for every member
   independently of polynomial invariance.

## Proof map for individual steps

| Manuscript | Lean statements | What the statements establish |
| --- | --- | --- |
| Lemma 2.1, equations (2.3)–(2.5) | [`cut`, `f_join`, `transfer`](../Proofs/TangleSecondOrder.lean), [`Surgery.filling`](../Proofs/ConwaySurgery.lean) | The normalized cut correction, propagation law and quadratic dependence on the filling parameter in the ring of truncated series. |
| Lemma 3.2 | [`reciprocal`, `cubic_step`](../Proofs/TangleRationalBound.lean), [`Box.rotation`, `Box.Descent.bounds`, `Box.variance`](../Proofs/ConwayJets.lean) | A rotated column satisfies the reciprocal equation. A finite Euclidean descent bounds the cubic logarithm. A finite exponent expansion bounds the variance, allowing arbitrary common shifts. |
| Proposition 3.1 | [`Box.equation`, `Box.compare`](../Proofs/ConwayClosure.lean), [`Exceptional.polynomial`, `Exceptional.cap`](../Proofs/ConwayExceptional.lean), [`Triple.strong`, `Triple.Cap.gap`](../Proofs/ConwayTriple.lean) | Equation (3.3) follows from the raw bracket jets. For the exceptional family the two explicit rational words give \((a_1,a_2,b_1,b_2)=(-2,-10,12,18)\) after transfer, hence \(132n^2+84n\) for all integers \(n\). Outside the sole exception \((l,\kappa)=(1,48)\) the lower bound is \(56l\). |
| Sections 4 and 5 | [`Connector.local_data`, `Connector.pin`](../Proofs/ConwayConnector.lean), [`Tree.Vertex.step`](../Proofs/ConwayVertex.lean), [`Tree.Branch.budget`](../Proofs/ConwayTree.lean) | Divisibility by 24 and 576, including the zero-denominator constraints, follows from the unit pairing. The cost induction allows arbitrary finite depth. Each path is credited where it is first joined. |
| Lemma 5.1 | [`M.short`](../Proofs/ConwayWords.lean), [`M.remark`, `M.correct_marks`](../Proofs/ConwayEdge.lean), [`V.mark`, `V.leaf`, `V.collar_edge`](../Proofs/ConwayMarking.lean) | Balanced twists work simultaneously. The exact integral lift can be shortened. The compensating translation restores the action on all marked points, even when the generating twists and turns move the origin. |
| Lemma 5.1, geometric realization | [`Pillow.full`, `quarter`, `flips`](../Proofs/ConwayPillow.lean), [`balanced`, `cycle`, `commute`](../Proofs/ConwayCollar.lean), [`Strip.seams`, `uniform`, `supported`](../Proofs/ConwayIsotopy.lean), [`Path.original`, `reversible`, `marked`](../Proofs/ConwayWordPath.lean) | Starting from the original affine map, compute both collar offsets. A bounded word agrees everywhere after recharting. Its generators deform through invertible maps with constant images of the four corners. |
| Lemma 5.1, folds and local disk | [`Path.inverse_drawing`, `Path.joint`](../Proofs/ConwayContinuity.lean), [`Disk.onto`, `folded`, `marked`, `inner`, `core`](../Proofs/ConwayDisk.lean) | The entire drawing and its inverse satisfy the joint estimate on the quotient. The piecewise linear coordinates cover the diamond, identify precisely the seams, and send translation by one to central inversion on the inner polygon. |
| Theorems A–C | [`Assembly.Picture.draw`, `Assembly.main`](../Proofs/ConwayAssembly.lean), [`Connector.paper`, `Connector.level_one`](../Proofs/ConwayConnector.lean) | There is a system of words with total cost \(d\) satisfying \(24d\le5\kappa\), \(2d\le63L\) and \(48L\le\kappa\le288L\). The zero, equality and level-one implications hold for the recursive scores. |
| Corollary 1.1 | [`Stability.remainder`, `Stability.deficits`](../Proofs/ConwayStability.lean) | Removing only isolated extremal terms preserves both numerical deficits for the charged cost. The remaining words have cost \(d'\) with \(4d'\le 5(\kappa-48L)\) and \(4d'\le5\kappa-24c\) for any \(c\) bounded above by the original charged cost. |
| Section 6, peripheral curves | [`Boundary.recover`, `peripheral`, `vertical_line`, `splice`](../Proofs/ConwayPeripheral.lean) | Three filling orders determine the entire inclusion row up to sign. The primitive kernel and a companion give peripheral bases in which the map interchanges meridian and longitude. |
| Lemma 6.1 and Theorem D | [`Band.congruent`](../Proofs/SeifertBand.lean), [`TwoFillings.derivative`, `difference`, `scale`, `index`, `splice`](../Proofs/ConwayTwoFillings.lean) | A change of basis identifies the two forms. Two raw filling words and a common surgery coefficient give the scale from the reference tangle. The normalized cut and wheel pairing then give the factor 288 and additivity. |
| Theorem D and Lemma 7.1 | [`LMO.Tensor.contractions`, `constants`, `seifert`, `splice`](../Proofs/SeifertTensor.lean), [`LMO.Params.universal`](../Proofs/SeifertWheels.lean), [`LMO.Params.normalized`](../Proofs/SeifertCalibration.lean) | Alternating tensors evaluate every matching of the relevant wheels. The connected projection gives both formulas. A second derivation of the Seifert constants uses two lens evaluations and one splice. |
| Sections 3, 7 and 8 | [`Pants.cyclic`, `cap`, `exterior`, `join`](../Proofs/ConwayPants.lean), [`Sections.change`, `family`, `extremal`, `regular`, `trefoil`](../Proofs/ConwaySections.lean) | The meridian relations give an explicit integral quotient and the order relation for any further filling. Balanced twists put each signed exceptional triple in the displayed form and give the peripheral coordinates for either trefoil hand. |

## The geometric part of Lemma 5.1

The following statements live in `Jones.Arborescent.Pillow.Geometry`.
Every space carries its Mathlib topology.

1. [`projection` and `boundaryT2`](../topology/ArborescentTopology/Base.lean)
   prove that the projection from the real plane is open and the quotient
   is Hausdorff. The [two closed faces](../topology/ArborescentTopology/Faces.lean)
   have exactly their perimeters in common. A [square bipyramid](../topology/ArborescentTopology/Double.lean)
   and radial projection give [`sphere` and `sphere_mark`](../topology/ArborescentTopology/Sphere.lean),
   a homeomorphism with \(x^2+y^2+z^2=1\) taking the four distinct
   corners to \((\pm1/\sqrt{2},\pm1/\sqrt{2},0)\).
2. [`drawing`](../topology/ArborescentTopology/Drawing.lean)
   converts the distance estimates at the folds into a jointly
   continuous family of homeomorphisms with jointly continuous inverses.
   Its initial map is the given affine marking. The images of all
   four corners are stationary.
3. [`Patch.chart`](../topology/ArborescentTopology/Patch.lean)
   identifies the closed region \(u\ge 1/3\) with the planar diamond.
   [`Patch.ring_eq`](../topology/ArborescentTopology/Annuli.lean) describes
   the fold using Mathlib's additive circle. The [ray extension](../topology/ArborescentTopology/Rays.lean)
   gives [polar coordinates](../topology/ArborescentTopology/Polar.lean)
   on the entire disk. [`Patch.ambient_ends`](../topology/ArborescentTopology/Ambient.lean)
   identifies the terminal shear and its inverse with the two senses
   of this ambient half twist.
4. [`Patch.crossing_unique` and `Patch.linear_crossing`](../topology/ArborescentTopology/Crossing.lean)
   compute the projection of two disjoint embedded arcs in the
   cylinder. Their only double point occurs at time \(1/2\), with
   slopes \(\pm4/3\) and heights \(\pm1/3\). [`Patch.single` and `word_steps`](../topology/ArborescentTopology/Steps.lean)
   use these tracks in the cylinder homeomorphism and apply it to
   the precise generators used by the word calculation.
5. [`Gluing.reglue`](../topology/ArborescentTopology/Gluing.lean)
   constructs a homeomorphism between the quotients glued at the
   two ends of the isotopy. The [collar interpolation](../topology/ArborescentTopology/Cylinder.lean)
   fixes both exterior pieces and the four connecting strands pointwise.
   [`Box.simultaneous`](../topology/ArborescentTopology/Simultaneous.lean)
   does this on any discrete family of collars. [`from_picture`](../topology/ArborescentTopology/Attachments.lean)
   records every marked edge map and rational leaf meridian in order.
   [`from_jones`](../topology/ArborescentTopology/FromJones.lean) applies
   the construction to the picture and its reduced remainder.

## Rational tangles and their closures

The proof of the rational base case constructs all the following spaces
and maps. The namespace is still `Jones.Arborescent.Pillow.Geometry`.

1. The [closed round three-ball](../topology/ArborescentTopology/Ball.lean)
   uses radial coordinates with the marked boundary above. The
   [horizontal matching](../topology/ArborescentTopology/Slope.lean)
   is the projection of all horizontal lines through the integer lattice.
   Push both intervals in to radius \(1/2\) and join their endpoints to
   the boundary radially. [`Ball.rational_arcs`](../topology/ArborescentTopology/Intervals.lean)
   proves that both intervals together embed, with exactly the four
   marked endpoints on the boundary.
2. [`Ball.rational`](../topology/ArborescentTopology/Rational.lean)
   reads the original turns and signed twists of a rational expression.
   [`Ball.mapped_relative`](../topology/ArborescentTopology/Relative.lean)
   tapers the angular isotopy to the identity on the outer sphere.
   Affine action sends the whole matching to the integral lines of
   the specified slope. [`Ball.equal_slope`](../topology/ArborescentTopology/Rational.lean)
   proves the sufficiency of equality up to sign by an ambient
   isotopy fixing the entire boundary for every time.
3. [`Three.hem_eq`](../topology/ArborescentTopology/Hemispheres.lean)
   identifies exactly where the two balls meet in a polyhedral
   [three-sphere](../topology/ArborescentTopology/ThreeSphere.lean).
   The [pasting theorem](../topology/ArborescentTopology/Paste.lean)
   checks compatible ambient motions there. The second ball uses
   [the reference reflection](../topology/ArborescentTopology/Pairing.lean)
   \(J(u,v)=(1-u,v)\), producing the sign in the numerator pairing.
4. [`linear_path`](../topology/ArborescentTopology/Linear.lean)
   constructs an isotopy from the identity to each determinant-one
   linear boundary map. Here marks can move. A unit pair of directions
   thus reduces to [the horizontal and vertical matchings](../topology/ArborescentTopology/Standard.lean).
   [`Three.round_reference`](../topology/ArborescentTopology/Straighten.lean)
   straightens their closure to the round equator. The final conclusion
   [`Three.Unknotted`](../topology/ArborescentTopology/RationalClosure.lean)
   requires a jointly continuous family of homeomorphisms and inverses
   starting at the identity and carrying the subset to that circle.

The polynomial input is still computed by the expression bracket. The
proof assumes no general recognition or rational classification theorem.
The projection comparison below proves Jones invariance for embedded circles.

## Keeping track of translations

For any two subsets of the ball, [`Three.transfer`](../topology/ArborescentTopology/Transfer.lean)
moves an affine operation \(g\) across the gluing by the map \(Jg^{-1}J\).
A right shear of exponent \(n\) becomes a left shear with offset
\((0,-n)\). For \(n=1\) the two shears send the origin to different
marked values. [`Three.numerator_swap`](../topology/ArborescentTopology/Swap.lean)
exchanges the balls by an ambient isotopy.

[`Placed`](../topology/ArborescentTopology/Placed.lean) retains arbitrary
integral offsets. Its `move_iff` proves that every elementary `Move`
preserves the full set of possible placements. The `AllClosures` lemmas
prove the swap, cap, turn and signed twist steps for these choices.
The operation at a sum is a parameter in these statements. The proof
does not identify the two shears as marked maps.

[Horizontal sum](../topology/ArborescentTopology/Joining.lean) now has
a concrete implementation. [The two end disks](../topology/ArborescentTopology/EndDisks.lean)
are exchanged by the reflection used in the numerator pairing.
The [slice coordinates](../topology/ArborescentTopology/Slice.lean)
identify the ball with an interval of disks with their rims identified.
`embed_embedding`, `embed_onto` and `embed_meet` verify that the two
subballs cover the ball and meet precisely in the middle disk. `ends`
checks both the surviving marks and the two pairs identified there.
A [piecewise linear stretch](../topology/ArborescentTopology/Stretch.lean)
fixes the whole boundary in the double cone model. In the resulting
coordinates [`flat_eq`](../topology/ArborescentTopology/Strands.lean)
identifies the pushed-in horizontal tangle, including the radial ends,
with the two straight strands through the marked disk points.

[Reassociation](../topology/ArborescentTopology/Reassociate.lean) is
an ambient isotopy for arbitrary subsets of the three balls. In the
closed three-sphere two cuts slide from the quarter and half positions
to the half and three-quarter positions. Every point on the common rim
is fixed. Together with the swap this gives the cyclic move.
[`Three.root_motion`](../topology/ArborescentTopology/ChangeRoot.lean)
starts with any placements of both expressions under horizontal sum.
For every `Raw.Root` derivation it constructs target placements and an
ambient isotopy of their numerator closures. The target markings can
depend on the input placements.

Every placement agrees with the horizontal tangle outside a closed
subset of the open ball. [`placed_collared`](../topology/ArborescentTopology/Collared.lean)
proves this by induction and obtains uniform control both in slice and
in radial coordinates. [Alexander's trick](../topology/ArborescentTopology/Alexander.lean)
turns a boundary-fixing homeomorphism of the ball into an isotopy
relative to the boundary. [`Three.AllClosures.neutral`](../topology/ArborescentTopology/Neutral.lean)
uses this on the straight ends to remove a horizontal summand.

A [shear supported on one disk](../topology/ArborescentTopology/EndShear.lean)
is joined to the original affine shear through maps with constant
marked values. [`Collared.extend`](../topology/ArborescentTopology/Adjust.lean)
lets the boundary map change while retaining the whole tangle image.
[`SumBall.slide`](../topology/ArborescentTopology/Slide.lean) moves any
integral shear across the middle disk by an isotopy relative to the
outside sphere. The second map has the reflected offset. This gives
[`Three.AllClosures.slide`](../topology/ArborescentTopology/SlideRule.lean)
for both signs, with arbitrary input placements.

The [vertical pairing](../topology/ArborescentTopology/Caps.lean)
is exactly the sum of two opposed caps. [`cap_rays`](../topology/ArborescentTopology/CapCone.lean)
straightens one cap into two radii by an isotopy fixing the whole
boundary. [`Three.cut_at_vertical` and `Three.replace_arc`](../topology/ArborescentTopology/SplitAt.lean)
identify the closed arc on either side of the cut and the effect of
replacing the arc by two radii.

## Splitting at a vertical tangle

A [shrinking sequence](../topology/ArborescentTopology/ShrinkData.lean)
gives a [quotient comparison](../topology/ArborescentTopology/ShrinkLimit.lean)
for a single exceptional fibre. The comparison fixes a designated
boundary pointwise and takes the marked subset to its quotient image.
[`SumBall.relative_rays`](../topology/ArborescentTopology/CoreShrink.lean)
uses this to straighten an arc with radial ends given contractions
of the inner balls by homeomorphisms preserving the arc. It includes
the step that localizes those contractions to arbitrarily small
neighborhoods of the inner ball.

[One-point compactification](../topology/ArborescentTopology/ArcModel.lean)
identifies the proper arc in the open ball with its radial closure
minus the point at infinity. Given an ambient unknotting, rotate
the resulting standard circle to put that point at a pole. The
[latitude maps](../topology/ArborescentTopology/Squeeze.lean) contract
each compact set away from that pole into any neighborhood of the
opposite pole. They preserve the circle and fix a neighborhood of
infinity. Their [lifts](../topology/ArborescentTopology/LiftArc.lean)
therefore fix an entire outer shell. [`Three.straight_arc`](../topology/ArborescentTopology/ArcStraight.lean)
combines these contractions with the shrinking lemma to obtain an
isotopy of the ball relative to the boundary.

[`Three.AllClosures.split`](../topology/ArborescentTopology/Detection.lean)
uses that isotopy on one side of the cut. The remaining closure is
unknotted by the other induction hypothesis. `Three.circle_sound`
now handles all six constructors of `Raw.Moves.Circle`. In particular
there is no hypothesis asserting that a move preserves knot type, or
that the sum of two unknots is unknotted.

## Crossing balls in the expression

The two [crossing strands](../topology/ArborescentTopology/TileBox.lean)
are the tracks of `Patch.crossing_unique` inserted in the actual ball
coordinates. [`SumBall.disk_rotate`](../topology/ArborescentTopology/Tile.lean)
matches the rotating diamond with the terminal sphere marking.
`twist_crossing` replaces a half twist of any collared tangle by a sum
with one such crossing. [`single_crossing` and `join_relative`](../topology/ArborescentTopology/Concrete.lean)
give the base case and the isotopy relative to the outside sphere when
two tangles are joined. [`Diagram.placed`](../topology/ArborescentTopology/Diagram.lean)
realizes diagrams built from crossings, planar matchings, marked turns,
translations and sums. A signed monomial for the associated expression
implies an ambient isotopy for this realization. The local count agrees
with the number of crossing balls.

## Components of a smoothing

[`Partition.components`](../topology/ArborescentTopology/Components.lean)
counts the distinct Mathlib sets `connectedComponentIn A x` for points of
a compact subset decomposed into finitely many disjoint compact connected
pieces. [`Smooth.sum`](../topology/ArborescentTopology/Smooth.lean)
proves that joining two smoothings adds one internal component exactly
when both matchings are vertical. The [seam calculation](../topology/ArborescentTopology/SeamLoop.lean)
separates that component from both surviving caps and the outer boundary.
[`Smooth.components`](../topology/ArborescentTopology/CloseParts.lean)
counts the components of the reflected closure in the round three-sphere.
Besides the internal components, there are two for equal matchings and
one for opposite matchings.

## From all smoothings to the bracket

A [state](../topology/ArborescentTopology/States.lean) chooses one of
the two planar matchings independently at every crossing. Lean proves
that there are \(2^c\) choices for \(c\) crossing balls and that the
resolved diagram has no crossing balls. The [state sum](../topology/ArborescentTopology/StateSum.lean)
uses only these choices, their local powers of \(A\), and the number
of connected components of the smoothed subset in the round sphere.
Each component after the first supplies a factor \(-A^2-A^{-2}\).
[`open_expansion`](../topology/ArborescentTopology/OpenStates.lean)
proves the two open channels by testing against arbitrary integer
functions on exponents. `stateSum_coeff` and `normalized_coeff` identify
every coefficient of the closed sum before and after the framing shift.
In particular, `monomial_detection` uses no normalization.

## Orienting a single cycle

[`Diagram.odd_iff`](../topology/ArborescentTopology/Wiring.lean)
identifies the parity of the bracket at \(A=1\) with the endpoint
test for a single cycle. In particular `single_of_represents` derives
this test from the unit determinant condition. The
[orientation rules](../topology/ArborescentTopology/Oriented.lean)
allow arbitrary compatible seam arrows. Lean checks the
[marked sphere maps](../topology/ArborescentTopology/ArrowMaps.lean),
including the reversal across the closing seam. The
[local sign](../topology/ArborescentTopology/Signs.lean) is the sign of
the determinant of the projected oriented chords in overstrand,
understrand order. Both chords lie on the straight portions of the
actual tracks. `writhe_iff` proves existence and uniqueness of the signed
sum even though the orientation can be reversed.
[`oriented_expansion`](../topology/ArborescentTopology/Normalized.lean)
proves that after the writhe correction all exponents are multiples of
four. It gives the full coefficient list in \(t=A^{-4}\).

## From paths to an embedded knot

[`Diagram.wired`](../topology/ArborescentTopology/ArcSum.lean)
constructs disjoint injective Mathlib paths with the stated endpoints
for every tangle passing the no-internal-cycle test. In particular
[`wired_crossing`](../topology/ArborescentTopology/ArcWiring.lean)
uses the strands in the ball itself. The [path gluing](../topology/ArborescentTopology/Paired.lean)
tracks the only possible intersections at the seam.
[`Segment.circuit`](../topology/ArborescentTopology/Circuits.lean)
identifies the union of two paths meeting only at their endpoints
with \(\mathbb R/2\mathbb Z\).
[`Diagram.knot_embedding`](../topology/ArborescentTopology/Knot.lean)
gives an embedding of that circle into the round three-sphere with
image equal to the closure. `unit_circle` derives the circle conclusion
from state-sum coefficients and unit determinant.

The converse uses [`detached`](../topology/ArborescentTopology/Detached.lean)
to separate a nonempty compact interior piece once a cycle forms
in a ball. Equal endpoint pairings at the final closure also separate
the result into two disjoint compact sets. Thus [`connected_iff`
and `circle_iff`](../topology/ArborescentTopology/Connected.lean)
identify the single-cycle test both with Mathlib connectedness and
with being homeomorphic to the additive circle. The
[presentation theorem](../topology/ArborescentTopology/Presented.lean)
derives this test from connectedness of the input subset and uses the
oriented state sum of the given diagram.

## From any marked expression to crossing balls

[`diagram_of_placement`](../topology/ArborescentTopology/DrawInput.lean)
expands any placement of the original expression, replacing each
signed twist by a sum with a crossing ball. The result is isotopic
relative to the full outside sphere. `draw_presentation` counts exactly
one crossing ball per original twist. [`evaluate_draw`](../topology/ArborescentTopology/DrawBracket.lean)
identifies its state sum with the bracket of the original expression.
[`mutations`](../topology/ArborescentTopology/Translations.lean)
proves that changing the integral offsets at arbitrary nodes preserves
the single-cycle property, oriented writhe and polynomial. A balanced
set of four boundary arrows is fixed or reversed in its entirety by
each such change. The proof makes no isotopy claim about mutations.
`original_coefficients` combines these statements for any connected
closure of two placements.

## Shortening the embedded tangles

[`Redraw.balanced`](../topology/ArborescentTopology/Rebalance.lean)
proves relative isotopy when three balanced twists are distributed
at a sum. The twist on the left input contributes an offset on the
right input. [`word_placed`](../topology/ArborescentTopology/WordAction.lean)
permits the offset required by the original placement after the
linear part has been shortened. [`branch`](../topology/ArborescentTopology/BranchDraw.lean)
realizes each open plan with exactly the specified number of crossing
balls, leaving one map at the root. [`edge`](../topology/ArborescentTopology/TerminalDraw.lean)
uses the reflected transfer to compose these maps with the correct
adjoint and charge the middle edge just once. [`wind_motion`](../topology/ArborescentTopology/IntegralLeaf.lean)
absorbs an integral leaf by ambient isotopy.

[`realize_trace`](../topology/ArborescentTopology/ForestDraw.lean)
handles every trace constructor. At a vertical cut its conclusion
retains the two actual subsets of the ball and the isotopy to their
joint vertical closure. Each capped side gets its own recursive
realization. Elsewhere the output `ClosedDraw` consists of a pair of
diagrams, a single ambient isotopy and the exact sum of their
crossing ball counts. In `diagram_bound` these counts sum to at most
\(5\kappa/24\) and \(63L/2\) across the cut pieces.

## Projecting the tangle balls

[`Screen.xy`](../topology/ArborescentTopology/Shadows.lean) is projection
in a double cone with diamond cross sections. On all eight sectors
[`turn_view` and `flip_view`](../topology/ArborescentTopology/Symmetries.lean)
identify the precise action on the projected coordinates and the
height. For a sum, [`put_relative`](../topology/ArborescentTopology/Clearance.lean)
uses a vertical compression and a horizontal displacement, both
fixing the boundary, before embedding the inputs. On a subset satisfying
the height bound `Thin`, [`put_view`](../topology/ArborescentTopology/Halves.lean)
computes the resulting planar homeomorphisms and the common height
factor of one third. The operation preserves the height bound.
The theorem `seam` shows that two points from opposite sides
with identical projections are the same point in the ball.

[`Screen.open_projection`](../topology/ArborescentTopology/ProjectionCount.lean)
constructs a relative isotopy from every open diagram to a set in
the ball whose projection has exactly `d.count` double points.
[`Regular`](../topology/ArborescentTopology/Regular.lean) uses the
cardinality of the actual set of multiple values, excludes triple
fibres and requires two continuous lifted branches over opposite
diagonals in a single plane chart. [`tile_transverse`](../topology/ArborescentTopology/TileChart.lean)
constructs that chart from the coordinates of the two arcs.
[`thread_time`](../topology/ArborescentTopology/TileProjection.lean)
rules out additional intersections, including self-intersections.

## Closing the projection in the round three-sphere

The [projection](../topology/ArborescentTopology/HemisphereView.lean)
drops the height coordinate of a point on the round three-sphere
and normalizes the remaining vector to the square bipyramid. The
latter is already homeomorphic to the round two-sphere by `radial`.
[`frame`](../topology/ArborescentTopology/Perspective.lean) adjusts
the horizontal radius in each height slice by a ball homeomorphism
fixing the boundary. [`showAt_view`](../topology/ArborescentTopology/Outlook.lean)
then identifies the projection with that of the open diagram up to
a planar homeomorphism on each face. `clean_close` excludes any new
double points where the faces meet.

[`closed_projection` and `presented_projection`](../topology/ArborescentTopology/Spherical.lean)
prove avoidance of the two poles, the exact number of multiple values,
absence of triple fibres and a two-branch chart at each crossing.
[`minimum`](../topology/ArborescentTopology/Minimum.lean) proves
attainment of the minimum over ambiently isotopic representatives
with these projection conditions. `closed_bound` bounds this minimum
by the shortened cost for an uncut diagram. `project_pieces` applies
the construction to every capped piece at arbitrary depth.

## Vertical cuts with an unknotted side

[`erase_left` and `erase_right`](../topology/ArborescentTopology/Erase.lean)
give ambient isotopies removing either unknotted capped side.
[`prune`](../topology/ArborescentTopology/Pruned.lean) retains only cuts
whose two capped sides are nontrivial. Each retained side costs at
least one unit of the tree level. [`first_bound`](../topology/ArborescentTopology/FirstBound.lean)
therefore gives either the two projection bounds with the necessary
condition for equality, or an explicit vertical decomposition with
two nontrivial sides and curvature at least 96. In particular
`crossing_bound` proves the minimum projection inequality for
curvature below 96 without a primeness hypothesis.

## Carrying a summand through a marking

[`turn_attach`](../topology/ArborescentTopology/KnottedCap.lean) shows
that adjoining the vertical tangle on either side of any collared tangle
and turning the result gives a tangle with one straight horizontal
strand. [`room` and `commute`](../topology/ArborescentTopology/SupportedJoin.lean)
place the change to the other strand in a single quadrant.
[`protected_marking`](../topology/ArborescentTopology/Protected.lean)
uses shears supported off that quadrant and an integral offset to
handle any determinant-one matrix. [`move_attachment`](../topology/ArborescentTopology/OneStrand.lean)
gives the resulting relative isotopy for every marking. Its output
retains the side of attachment and any change of the four marks.

## One shortened diagram for the whole knot

[`Weighted`](../topology/ArborescentTopology/Weighted.lean) keeps track
of attached strands on the horizontal leaves of an expression.
[`Budget`](../topology/ArborescentTopology/Budget.lean) records ordinary
crossing costs and the number of distinguished inputs. With one such
input the induction must produce an open drawing of its complement.
[`thread`](../topology/ArborescentTopology/Threading.lean) moves the
attachment to a leaf. [`peel`](../topology/ArborescentTopology/Peel.lean)
can therefore clear the integral or vertical leaf at a reduction step.
The [branch](../topology/ArborescentTopology/BudgetBranch.lean)
and [closing](../topology/ArborescentTopology/BudgetClose.lean)
constructions keep the same costs in the presence of attachments.

At a cut, [`one_side`](../topology/ArborescentTopology/JoinClosures.lean)
holds one tangle aside and shortens the other. The second application
keeps the first drawing attached. [`single_diagram`](../topology/ArborescentTopology/Whole.lean)
thus realizes the entire cost by one diagram in the original isotopy
class. The argument works even when both sides are nontrivial. It
does not require a separate crossing-number theorem for arbitrary
connected sums. [`trace_projection` and `reduction_bound`](../topology/ArborescentTopology/ProjectionTheorem.lean)
pass to a regular projection in the round sphere and then to the
minimum. The deficit bounds here concern the remaining drawing words.

## Finiteness of the knot classes

Even with a fixed tile count there can be arbitrarily many changes
of marking, turns, and sums with a zero-tile diagram.
[FiniteOrbit](../topology/ArborescentTopology/FiniteOrbit.lean)
reduces the action of the turns and translations to a finite orbit.
For an open tangle without a closed component,
[FinitePictures](../topology/ArborescentTopology/FinitePictures.lean)
reduces the zero-tile case to a horizontal or vertical pair.
A vertical pair can cap one end of the other tangle. After rotation
only one strand carries the remaining tangle, and
[`single_cap`](../topology/ArborescentTopology/FiniteCaps.lean)
shows that further caps need no new representatives.

[`Listing.finite_open` and `finite_closed`](../topology/ArborescentTopology/FiniteKnots.lean)
then give finite sets of representatives up to relative and ambient
isotopy, respectively. In particular `finite_curvature` covers the
connected determinant-one presentations below any curvature bound.
`finite_jets` fixes the constant, linear and quadratic terms of the
formal Laurent expansion at −1. The proof allows negative exponents.
`finite_level` also applies to a level bound with a certified cost.

## Geometric equality cases

[`Extremal.reverse_boxes`](../topology/ArborescentTopology/Permute.lean)
uses a horizontal flip and its exact transfer across the closing
sphere. Together with cyclic permutation this orders the three rational
boxes. For denominators 2, 3 and 5, the unit determinant equation
forces the numerators to become \((-e,e,e)\) with \(e=\pm1\) after
integral shifts summing to zero. The balanced isotopy performs those
shifts simultaneously.

[`Extremal.equality`](../topology/ArborescentTopology/SignedFactors.lean)
starts with a connected presentation whose determinant is one. Equality
in the crossing bound or the lower bound for the recursive level gives
a decomposition by vertical cuts into these two signed pretzels and
unknots. The number of pretzels is exactly the level.
At curvature 48, `first_gap` gives a single signed pretzel up to ambient
isotopy. [`ten_tiles`](../topology/ArborescentTopology/TenTiles.lean)
gives both signs connected presentations and projections with ten
crossings, determinant one and curvature 48.
[ProjectionSharp](../topology/ArborescentTopology/ProjectionSharp.lean)
proves the converse for any number of summands in either the vertical
cut model or the model with arbitrary ball charts.

## Stability for the embedded remainder

[`Trimming.reopen`](../topology/ArborescentTopology/OpenAgain.lean)
holds a trivial strand aside when shortening a vertically closed piece.
It then removes that strand at either end of the shortened tangle.
This makes it possible to glue the shortened pieces together.
The endpoint pairing test proves that a vertical sum is connected if
and only if both capped sides are connected.

[`Trim`](../topology/ArborescentTopology/CutTrees.lean) records two
matching trees of actual vertical cuts. Each leaf keeps its ambient
isotopy class or replaces a signed pretzel by an unknot. The index
counts the replacements. [`Capped.trim`](../topology/ArborescentTopology/CombineCuts.lean)
assembles one drawing with cost bounded by the score of the stripped
forest. When nothing is removed we can take the original knot itself.

[`stability`](../topology/ArborescentTopology/Stability.lean) gives an
embedded circle \(J\), a Conway diagram for it, and both bounds
\(4c(J)\le 5\kappa-24c(K)\) and \(4c(J)\le 5(\kappa-48L)\).
Here \(L\) is the connected forest evaluation. `finite_remainders`
gives finiteness up to ambient isotopy when either deficit is bounded.
If no iterated vertical cut exposes a signed pretzel, including the
uncut knot itself, `no_factor` gives \(28c(K)\le5\kappa\).
The matching trees keep the parenthesization of the sums.

[CutCircle](../topology/ArborescentTopology/CutCircle.lean) splits an
embedded circle into arcs along a closed cover meeting in two points,
provided both sides contain points off the seam.
[PolarRays](../topology/ArborescentTopology/PolarRays.lean)
puts the two radial closing segments on a diameter.
[HemiArcs](../topology/ArborescentTopology/HemiArcs.lean) and
[RestoreBalls](../topology/ArborescentTopology/RestoreBalls.lean)
then construct the two punctured pairs and restore the summands.
[BallSum](../topology/ArborescentTopology/BallSum.lean) proves that
every collared vertical cut of a circle is a connected sum with ball
charts and radial collars. No diagram of either summand is needed.
The charts allow either orientation. [BallFactors](../topology/ArborescentTopology/BallFactors.lean)
gives the equality implication and the matching stability decompositions
using these actual knot pairs.

## Boundary and horizontal double covers

[`BranchMap`](../topology/ArborescentTopology/BranchMap.lean) is a
quotient by a continuous involution with a specified fixed locus
downstairs. The fibers have cardinality one over that locus and two
elsewhere. For compact Hausdorff total spaces and Hausdorff bases,
separation of the two sheets gives Mathlib's `IsCoveringMapOn` off
the branch set and `IsCoveringMap` on the restricted complement.

[`pillow`](../topology/ArborescentTopology/TorusCover.lean) uses two
copies of Mathlib's additive circle of period two. The four branch
values are exactly the marked corners of the pillowcase.
[`horizontal`](../topology/ArborescentTopology/Solid.lean) uses
the [meridian disk](../topology/ArborescentTopology/BridgeDisk.lean)
times this circle. Reflection on the disk and negation on the circle
have quotient the original round ball, branched over the two
horizontal strands. [`wall_fibre` and `wall_range`](../topology/ArborescentTopology/SolidWall.lean)
identify its whole boundary restriction with the pillowcase map.
The [rim parameter](../topology/ArborescentTopology/RimLoop.lean)
is the first torus coordinate on each meridian disk.

## Rational meridians upstairs

[`lift_line` and `lift_forget`](../topology/ArborescentTopology/TorusAction.lean)
track the linear part and integral translation of every affine
marking on the torus. The [boundary parametrization](../topology/ArborescentTopology/TangleCover.lean)
commutes with the deck involution. Relative isotopies leave it
unchanged.

[`rational_word`](../topology/ArborescentTopology/Meridians.lean)
constructs the solid-torus double cover for every rational tangle
word, including the geometric terminal disk twists. For the word's
column \((q,p)\), the inverse image of each projected lattice line is
a single embedded circle of direction \((q,p)\) and bounds a properly
embedded meridian disk. `seam_line` computes the direction of a
reflected partner. `seam_pair` identifies the determinant of the
two directions in one chart with the symmetric pairing of the
original columns. The homology calculation for a general filling is
a separate statement.

## Covers of arbitrary diagrams

[`Ports`](../topology/ArborescentTopology/Sew.lean) sews two compact
Hausdorff spaces along a pair of embeddings from the same compact
space. The quotient is [Hausdorff](../topology/ArborescentTopology/HausdorffQuotient.lean).
[`Match.branched`](../topology/ArborescentTopology/MatchCovers.lean)
constructs the new quotient map and involution and proves both the
orbit and fixed point tests across the seam.

For a horizontal sum the gluing space is the
[annulus](../topology/ArborescentTopology/AnnularPort.lean) covering
the attaching disk. The two unused annuli form the
[new parametrized torus](../topology/ArborescentTopology/AnnularJoin.lean).
For a [numerator closure](../topology/ArborescentTopology/Filling.lean)
the sewing identifies the two tori by the lift of the reflecting map.
When the partner is rational, `filling_disk` exhibits the meridian disk
in the glued space and identifies its exact intersection with the
exterior.

[`Piece.diagram` and `constructed`](../topology/ArborescentTopology/AllCovers.lean)
now apply at arbitrary depth. [Connectedness](../topology/ArborescentTopology/ConnectedCover.lean)
uses the fact that a nonempty clopen subset of the total space maps
onto the connected base and hence contains every singleton fiber.
The chart construction below verifies the manifold property.
Uniqueness of the branched cover and the full homology-sphere
assertion require further work.

## Additive periods and the fundamental group

A [cocycle](../topology/ArborescentTopology/Cochains.lean) with values
in any abelian group assigns increments near the diagonal, locally
given by differences of a function. These increments define the
[topology](../topology/ArborescentTopology/SheetSpace.lean) on a
[translation cover](../topology/ArborescentTopology/SheetCover.lean).
A continuous section is equivalent to a global potential.
[`Periods.integral`](../topology/ArborescentTopology/Integrals.lean)
uses Mathlib monodromy to integrate the cocycle on path homotopy
classes. Homotopy lifting supplies a potential on a contractible domain.
[`Periods.same_character`](../topology/ArborescentTopology/ZeroPeriods.lean)
shows that on path-connected, locally path-connected spaces, two
cocycles give the same homomorphism on Mathlib's fundamental group
exactly when their difference has a global potential.

## Additive cocycles under sewing

[`exact_sewn`](../topology/ArborescentTopology/Descent.lean) checks
exactness of a cocycle on the sewn space by checking both restrictions
when the seam is connected. The potentials can differ by only a constant
on the seam. Conversely [`sew`](../topology/ArborescentTopology/SewPeriods.lean)
constructs a global cocycle with prescribed classes on the two pieces
when their restrictions differ by a potential on the gluing space.
[Local primitives](../topology/ArborescentTopology/SeamPotentials.lean)
are adjusted at each point before passage to the quotient. This avoids
assuming that a path crosses the seam only finitely often.

## Boundary periods

[`Periods.Row`](../topology/ArborescentTopology/TorusPeriods.lean)
classifies closed additive cocycles on the actual boundary torus
modulo potentials by two periods. The proof lifts to the plane and
constructs every pair using the [circle cover](../topology/ArborescentTopology/Unwind.lean).
On a [solid torus](../topology/ArborescentTopology/CirclePeriods.lean)
the meridian period vanishes and the longitude period is arbitrary.
[Changing the marking](../topology/ArborescentTopology/RestrictRow.lean)
acts on the periods by the integral matrix, independently of the
translation. [`horizontal_boundary`](../topology/ArborescentTopology/SumPeriods.lean)
identifies the common longitude and adds the meridian periods. The
two half-meridians on the internal annulus have opposite signs in
this calculation.

## From primitive columns to the determinant

A [profile](../topology/ArborescentTopology/Profile.lean) for a marked
cover with primitive column `(q,p)` says that its cocycle classes
with values in any abelian group are in bijection with elements `g`
of that group, via the boundary periods `(−pg,qg)`.
[`Profile.sum`](../topology/ArborescentTopology/SumProfile.lean) proves
this for a primitive sum using Bézout and sewing. The [induction](../topology/ArborescentTopology/DiagramProfile.lean)
applies to arbitrary marked placements and to the constructed
diagram covers. The vertical piece uses the quarter-turn of the
standard solid torus so that its boundary parametrization is explicit.

[`filling_cyclic`](../topology/ArborescentTopology/FillingProfile.lean)
proves that gluing two such pieces restricts the parameter to the
kernel of multiplication by the column pairing. For connected
presentations [`diagram_cyclic`](../topology/ArborescentTopology/CoverDeterminant.lean)
identifies that kernel with the kernel of multiplication by the
oriented state sum at −1. In the unit case both columns are
automatically primitive and `unit_exact` proves that every closed
additive cocycle on the constructed branched cover has a potential.

## Comparison with the abelianized fundamental group

[`Small.all_characters`](../topology/ArborescentTopology/AllCharacters.lean)
represents every character by a cocycle on a path-connected, locally
path-connected space in which sufficiently small based loops contract
in the ambient space. It constructs increments from
[paths between arbitrary endpoints](../topology/ArborescentTopology/LoopValue.lean),
proves that they [locally admit potentials](../topology/ArborescentTopology/SmallLoops.lean),
and uses Mathlib subpaths to recover the character by integration.
[Change of coefficients](../topology/ArborescentTopology/PeriodChange.lean)
commutes with this comparison. [`Cyclic.abelianization`](../topology/ArborescentTopology/CyclicFirst.lean)
applies it to the universal abelian quotient of Mathlib's fundamental
group and constructs an isomorphism with `ZMod n.natAbs`, including
the infinite cyclic case at zero.

## Local topology and the first abelian quotient of the covers

[Local extension](../topology/ArborescentTopology/LocalExtension.lean)
starts with Mathlib's Tietze extension theorem on real intervals.
The [two-sided extension](../topology/ArborescentTopology/ExtendSides.lean)
uses a continuous function separating the pieces, obtained from
[distances in the base](../topology/ArborescentTopology/ExtendSewn.lean).
Maps extend first on the common zero set and then on both sides.
This yields local extension for [each constructed cover](../topology/ArborescentTopology/CoverExtension.lean).
[Based local contractions](../topology/ArborescentTopology/LocalContractions.lean)
give local path connectedness and kill small loops, including at the seam.

[`piece_first` and `cover_first`](../topology/ArborescentTopology/CoverFirst.lean)
identify the abelianized fundamental group as infinite cyclic for
each primitive piece and cyclic of order `|V(−1)|` for the closed
cover when the two columns are primitive and the value is nonzero.
The zero value gives the infinite cyclic group. At unit determinant,
`determinant_one` packages the actual branched cover, covering of
the complement, local contractibility, path connectedness and trivial
abelianization at every base point. Here the abelianization is defined
directly using Mathlib's fundamental group. An identification with
singular homology and a computation of the higher groups remain separate.

## Preferred longitude and filling orders

The [induced map](../topology/ArborescentTopology/BoundaryLoops.lean)
on abelianized fundamental groups uses Mathlib's fundamental group map.
Straight lines from any point of the plane to its integral translates
define the [torus basis](../topology/ArborescentTopology/TorusBasis.lean).
The affine lifts act on this basis by their exact integral matrices.
For an exterior with primitive column `x`, [`Profile.coordinates`](../topology/ArborescentTopology/Longitude.lean)
identifies inclusion of a slope `d` with `det(d,x)` in a choice of
integer coordinate. Thus the kernel consists precisely of the multiples
of `x`, and a determinant-one companion gives a generator.

[Solid tori](../topology/ArborescentTopology/RationalFills.lean)
are constructed for all primitive slopes. The core is an embedded
circle and removing the open solid-torus neighborhood leaves the
image of the original piece. [`diagram_fillings`](../topology/ArborescentTopology/FillingOrders.lean)
proves that filling along a primitive `d` gives the cyclic group of
order `|det(d,x)|` with zero denoting the infinite cyclic group.
[`primitive_filling`](../topology/ArborescentTopology/FillingOrders.lean)
constructs a filling with trivial abelianization for every such exterior.

## The standard splice on the actual torus

[Meridian and longitude frames](../topology/ArborescentTopology/SpliceFrames.lean)
include the exterior inclusion, a determinant-one basis and a
solid-torus filling with trivial abelianization. With the sign convention
of the explicit lift, one reverses both generators on the right.
[`marked_splice`](../topology/ArborescentTopology/GeometricSplice.lean)
specifies precisely which points of the two spaces coincide, and
proves that the induced map of the torus swaps the two integral basis
coefficients. The result allows every determinant-one matrix and
every integral offset. `cover_splice` applies this to the actual cut
of a connected unit-determinant presentation. This establishes the
peripheral identification used by the paper. Evaluating a topological
invariant of the splice is a further step.

## Three-manifold charts

[Local charts](../topology/ArborescentTopology/LocalModel.lean) use
Mathlib's `OpenPartialHomeomorph` and `ChartedSpace`.
A [product collar](../topology/ArborescentTopology/SolidCollar.lean)
starts on the solid torus. Two [half solid tori](../topology/ArborescentTopology/HalfSolid.lean)
meet exactly along the required annulus and together give a
standard solid torus with the specified boundary marking.
[Paired collars](../topology/ArborescentTopology/PairedBands.lean)
embed in each sewn space. [Shrinking the collar](../topology/ArborescentTopology/NarrowBand.lean)
inside that neighborhood transports the solid-torus model across
the [annular seam](../topology/ArborescentTopology/AnnulusCharts.lean),
including both rim circles. The [last gluing](../topology/ArborescentTopology/TorusCharts.lean)
has a torus times an open interval around its seam.

[`Charts.branched_manifold`](../topology/ArborescentTopology/ClosedManifold.lean)
provides the connected compact Hausdorff second-countable total space,
charts modeled on real three-space, and the branched projection to
the round sphere for the given presentation. `integral_first` combines
these charts with the trivial abelianization and the peripheral
exchange for a connected presentation at unit determinant.

## Local form of the covering involution

[`Axis`](../topology/ArborescentTopology/Axis.lean) asks for arbitrarily
small embedded solid cylinders centered at each fixed point, with the
involution acting by the half-turn around the central interval.
The [two local models](../topology/ArborescentTopology/AxisModels.lean)
use the solid torus and the product of a torus with a real interval.
The [paired collars](../topology/ArborescentTopology/DeckBands.lean)
and the [annular sum](../topology/ArborescentTopology/AnnularAxes.lean)
preserve this symmetry. Relative isotopies now transport the
projection while retaining the same deck map and port by definition.
[`Charts.standard_cover`](../topology/ArborescentTopology/BranchCharts.lean)
proves the local form at every branch point of the closed three-manifold
cover of any presented link.

[SphereExact](../topology/ArborescentTopology/SphereExact.lean) proves
that every closed additive cocycle on the round three-sphere admits a
potential. [DensePeriods](../topology/ArborescentTopology/DensePeriods.lean)
extends this to cocycles on an open subset with local potentials at
the missing points and arbitrarily small connected approaches there.
[Colors](../topology/ArborescentTopology/Colors.lean) assigns a mod-two
transition cocycle to each double cover on its unbranched part.
[MatchColors](../topology/ArborescentTopology/MatchColors.lean) constructs
an equivariant homeomorphism over the base once the difference of these
cocycles admits a potential on the complement. This includes continuity
at the branch locus.

[Spiral](../topology/ArborescentTopology/Spiral.lean) unwinds the
punctured disk transverse to the branch axis. The punctured neighborhoods
are connected and the unwound space contracts to a point.
[BranchPeriod](../topology/ArborescentTopology/BranchPeriod.lean) proves
that every standard double cover has period one about each axis.
The difference of two transition cocycles therefore has a local potential
even at the missing points. [CoverComparison](../topology/ArborescentTopology/CoverComparison.lean)
deduces uniqueness over the round three-sphere and lifts homeomorphisms
of pairs. In particular any two presentations of ambient isotopic
links give homeomorphic total spaces. This proof includes disconnected
branch sets and requires no primitivity assumption.

[FiniteCovers](../topology/ArborescentTopology/FiniteCovers.lean)
constructs finite sets of diagram representatives for bounded curvature
or fixed Taylor coefficients under the unit condition, and for bounded
connected tensor evaluation of a traced forest. Their closed three-manifolds
exhaust the corresponding standard covers up to homeomorphism.
[DoubleSphere](../topology/ArborescentTopology/DoubleSphere.lean) and
[UnknotCover](../topology/ArborescentTopology/UnknotCover.lean) construct
the cover of the great circle by doubling the angle in one of two disks
whose product has boundary a three-sphere.
[ZeroCover](../topology/ArborescentTopology/ZeroCover.lean) proves that
every such cover is homeomorphic to the round three-sphere if the
connected tensor evaluation vanishes, or if the oriented state sum of
a connected presentation is one. The tensor evaluation here is still
attached to a traced forest.

[RelativeClass](../topology/ArborescentTopology/RelativeClass.lean) and
[CommonDivisor](../topology/ArborescentTopology/CommonDivisor.lean)
construct nonzero cyclic-coefficient classes restricting trivially to the
boundary at nonprimitive nodes. They survive filling and give the
[converse determinant test](../topology/ArborescentTopology/UnitObstruction.lean).
[CoverTransport](../topology/ArborescentTopology/CoverTransport.lean)
proves invariance of the unit condition under changes of diagram, even
without primitivity assumptions. For primitive halves it also proves
invariance of the absolute determinant under homeomorphism of covers.
[KnotCriterion](../topology/ArborescentTopology/KnotCriterion.lean)
proves that the abelianization of the fundamental group of any standard
cover of a presented link is trivial exactly when the link is a single
circle with determinant one. [BranchBound](../topology/ArborescentTopology/BranchBound.lean)
starts with trivial abelianization and constructs a shorter presentation
of the same branched cover with at most 63/2 times the tree level in
crossings. This uses a branch presentation as input.

## Where the mathematical argument enters

### From diagrams to marked trees

* `Diagram.AtOne.one_invariant` proves that the predicate “the oriented
  polynomial equals 1” is invariant under ambient isotopy. The proof
  uses the independently established topological characterization
  above. [AmbientJones](../topology/ArborescentTopology/AmbientJones.lean)
  gives a separate proof for every coefficient on embedded circles.

* `Assembly.main` constructs words for that data. It counts a unit shear
  as one crossing and a turn or residual half turn as zero. For any one
  edge, `Pillow.Path.original` starts a step earlier, with the old map and
  the two collars. It computes the translation, including the contribution
  of each turn, and agrees with the recharted gluing on the full quotient.
  This step uses the shortening construction in `Assembly.Edge.draw`.
* The branch proof works directly on subsets of the ball. General
  markings outside the explicit affine model still use the mapping class group description
  in Farb–Margalit §2.2.5.
* Lean now derives the curvature of a presentation from the source
  expression and its connected level from the tensor recursion.
  The paper identifies this latter evaluation with the connected LMO
  coefficient of the branched cover. Proposition 4.2 gives an equivalent
  expansion over unordered paths. Lean uses the recursion directly
  in units of \(m/12\) and \(C(P)/288\).

* At equality Lean realizes the signed pretzel factors geometrically.
  At tensor level one it identifies every cover with a signed
  \(2,3,5\) cover or a splice of two actual trefoil exteriors.
  The signed covers are homeomorphic to the same unit trefoil surgery.
  Lean identifies the branch factors with the torus knot up to mirror.
  Identifying the surgery with other models of the Poincaré sphere
  remains external.
  The cost equality in `Raw.main` concerns the charged budget. The
  affine transport argument proves the sharp crossing estimate in
  Lean independently of the paper's use of [Diao's result on crossing numbers](https://doi.org/10.1142/S0218216504003524).
  The stability proof only uses subadditivity. The paper counts internal
  exceptional vertices using (4.4). Lean charges their loss to the
  outward index at each step, including the case of a zero denominator.

### From coverings to surgery and LMO data

**Peripheral data.** The arithmetic `Boundary.recover` takes three
squared filling orders as input. For the constructed covers the
period and chart proofs above give the exterior inclusion, the
rational meridian and all primitive filling orders directly on
abelianized fundamental groups. In the product model of Section 7.2,
`Pants.cyclic` instead
constructs inverse maps between the quotient by two meridian relations
and the integers. `Pants.join` proves the peripheral interchange for two
such exteriors using just the signed unit pairing and the gluing
matrix.

**Product connector.** [PantsDisk](../topology/ArborescentTopology/PantsDisk.lean)
constructs disjoint embedded subdisks strictly inside the meridian disk.
[PantsProduct](../topology/ArborescentTopology/PantsProduct.lean)
identifies the annular gluing of two standard torus collars with the
product of the twice-punctured disk (two open disks removed) and a circle.
[PantsPorts](../topology/ArborescentTopology/PantsPorts.lean)
computes all three disjoint boundary embeddings in product coordinates.
[PantsSymmetry](../topology/ArborescentTopology/PantsSymmetry.lean)
restricts the solid-torus reflection and branch map to this product.
The involution is negation in every boundary chart.

[PantsUnion](../topology/ArborescentTopology/PantsUnion.lean)
starts with two compact pieces with collared tori, each attached along
a full inner torus of the product. It exhibits the same space as the
union of two copies of those pieces along the prescribed annuli,
with the remaining torus parametrized by the two exposed annuli.
[CutStrip](../topology/ArborescentTopology/CutStrip.lean) cuts a
product neighborhood from a given collar and
[ExpandPort](../topology/ArborescentTopology/ExpandPort.lean)
absorbs half of the connector into each adjoining piece.

**Trees of products.** [ProductTree](../topology/ArborescentTopology/ProductTree.lean)
starts with a space assembled from disk and pants products by full
torus gluings. Its hypotheses describe embeddings and their intersections.
They include no branch map or diagram. Inner boundary charts use the
coordinates of the disks removed from the base. In these coordinates
each incoming change of basis is in SL(2,ℤ). The last gluing uses a
matrix of determinant −1. All integral offsets are allowed.
[PortIsotopy](../topology/ArborescentTopology/PortIsotopy.lean) extends
a boundary isotopy across a collar. [PortTranslations](../topology/ArborescentTopology/PortTranslations.lean)
also allows a translation by any point of the torus. Thus gluings
isotopic to these affine maps suffice. Producing the isotopy from an
arbitrary homeomorphism still needs a mapping class theorem.
[PortCover](../topology/ArborescentTopology/PortCover.lean) constructs
covers inductively by turning these matrices into words.
[ProductBranch](../topology/ArborescentTopology/ProductBranch.lean)
gives the closed three-manifold charts and a standard branched covering
of the sphere. Trivial abelianized fundamental group forces a single
branch circle of determinant one. It gives a second presentation of the
same covering space with at most 63/2 times the traced tensor level in
crossings. This leaves the reduction of general graph homology spheres
to such products, including the role of arbitrary torus homeomorphisms,
and the identification of the level with the invariant of the space.

Conversely, [InsertPants](../topology/ArborescentTopology/InsertPants.lean)
separates the two tori in an annular sum and constructs an embedded
product between them. [TreeEquivalence](../topology/ArborescentTopology/TreeEquivalence.lean)
applies this to all diagram constructors. For compact Hausdorff spaces,
`Graph.tree_iff` proves that admitting the product-tree decomposition
is equivalent to being a standard double cover of a link with a Conway
presentation. The homeomorphism version is `Graph.presentation_iff`.

**Separating tori.** [CutObstruction](../topology/ArborescentTopology/CutObstruction.lean)
starts with a compact cut space and a quotient identifying exactly two
disjoint copies of a torus. It constructs a circle-valued map with a
nonzero integral period whenever the cut space is connected.
[CutPartition](../topology/ArborescentTopology/CutPartition.lean) and
[CutSides](../topology/ArborescentTopology/CutSides.lean) prove that a
closed three-manifold with trivial abelianized fundamental group has
exactly two connected compact pieces after such a cut. Both pieces
embed back in the manifold and meet exactly along the given torus.

[PortPeriods](../topology/ArborescentTopology/PortPeriods.lean)
extends a period class that vanishes on a torus by zero across the
other piece. Thus vanishing of all periods in the closed space forces
injectivity of restriction to the torus in each piece.
[PortDescent](../topology/ArborescentTopology/PortDescent.lean)
propagates injectivity through a product connector to both incoming
pieces. It also excludes a nonseparating cut inside a piece whenever
the remaining boundary lifts to the cut space.

**Base surfaces.** [TwistedTube](../topology/ArborescentTopology/TwistedTube.lean)
constructs the circle bundle over a Möbius band with reversal of the
fibre. [TwistedPeriod](../topology/ArborescentTopology/TwistedPeriod.lean)
exhibits a nonzero mod-two class which vanishes on its boundary torus.
[BasePeriods](../topology/ArborescentTopology/BasePeriods.lean)
proves injectivity of pullback for every continuous surjection of a
compact space onto a Hausdorff space with connected fibres. Thus if
a projection onto a capped base collapses the remaining boundary
to a point, any nonzero period on the base obstructs the piece.
This includes the torus base.

[ProjectiveBase](../topology/ArborescentTopology/ProjectiveBase.lean)
constructs the antipodal quotient of the round sphere and excludes it
by a mod-two class. [FaceDegree](../topology/ArborescentTopology/FaceDegree.lean)
lifts a circle-valued map to compute its winding, then extends it over
a disk when that winding vanishes. [FaceRelation](../topology/ArborescentTopology/FaceRelation.lean)
chooses a nonzero combination of two edge coordinates that kills the
winding of an arbitrary attaching map.
[SurfaceForms](../topology/ArborescentTopology/SurfaceForms.lean)
therefore forces the capped base to be a sphere given the usual polygon
presentations (sphere, projective plane or a single face attached to
a bouquet with at least two circles). Surface classification itself
is not part of this implication.

[ProjectionCollapse](../topology/ArborescentTopology/ProjectionCollapse.lean)
collapses the boundary circles of a base and proves that composing
the two projections preserves connected fibres.
[ProjectionExtension](../topology/ArborescentTopology/ProjectionExtension.lean)
extends the projection to the whole space by mapping each attached
piece to its own cap point.
[FibredRegion](../topology/ArborescentTopology/FibredRegion.lean)
now proves the spherical conclusion for a region of a closed
three-manifold with trivial abelianized fundamental group. It allows
any finite number of boundary tori with disjoint connected complementary
pieces, one per torus. The inputs include a projection of the central
region with connected fibres and a polygon presentation of the base
after collapsing its boundary circles.

**Combining the cuts.** [CutSystem](../topology/ArborescentTopology/CutSystem.lean)
allows disk, cylinder and pants products, twisted tubes and cuts leaving
a connected space. The full torus gluings come with isotopies to
affine maps. Trivial abelianized fundamental group eliminates twisted
tubes and nonseparating cuts throughout the decomposition.
[CutRealization](../topology/ArborescentTopology/CutRealization.lean)
proves that, for such a closed three-manifold, having this cut system
is equivalent to being a standard double cover of a presented link.
It constructs a single branch knot and bounds its crossing count in
terms of the traced level. The remaining geometric input for a general
graph manifold is the existence of the stated decomposition, including
the isotopies of torus maps.

[RectifyMatrix](../topology/ArborescentTopology/RectifyMatrix.lean) and
[RectifyLinear](../topology/ArborescentTopology/RectifyLinear.lean)
compute the unique winding matrix of each continuous torus map and
prove unimodularity for a homeomorphism.
[RectifyClass](../topology/ArborescentTopology/RectifyClass.lean)
checks the determinant condition and reduces the converse to a lift
with periodic displacement. [RectifyDescent](../topology/ArborescentTopology/RectifyDescent.lean)
descends an equivariant plane isotopy. [RectifyMotion](../topology/ArborescentTopology/RectifyMotion.lean)
constructs that isotopy by shrinking fundamental squares when the lift
fixes the two axes pointwise. [RectifyFrame](../topology/ArborescentTopology/RectifyFrame.lean)
isolates the remaining two straightening steps for the coordinate lines.

**Two fillings.** [JonesDerivative](../topology/ArborescentTopology/JonesDerivative.lean)
computes the logarithmic derivative from a framed bracket.
[EvenPartner](../topology/ArborescentTopology/EvenPartner.lean) gives
a cancelling pair and a full twist. Their signed crossing counts
give the same framing offset after the rational reference is removed.
[SeifertStates](../topology/ArborescentTopology/SeifertStates.lean)
proves that the two oriented smoothings coincide as subsets of the
three-sphere. [NormalizeExterior](../topology/ArborescentTopology/NormalizeExterior.lean)
realizes the chart changes on an unchanged exterior.
[TwiceLongitude](../topology/ArborescentTopology/TwiceLongitude.lean)
computes the attaching maps, their induced action and embedded meridian
disks. [SurgeryPair](../topology/ArborescentTopology/SurgeryPair.lean)
gives the two closed covering manifolds and the difference of the
logarithmic derivatives on the two knot diagrams for every primitive
input. The difference is 24 on the explicit reference.

[RationalPartner](../topology/ArborescentTopology/RationalPartner.lean)
constructs the solid-torus substitute in each of the two capped covers.
[DiagramSplice](../topology/ArborescentTopology/DiagramSplice.lean)
proves that twice the difference between the original curvature and
the sum of the two capped curvatures equals the product of the two
derivative differences. Each difference is a nonnegative multiple of
24 by [IntegralResponse](../topology/ArborescentTopology/IntegralResponse.lean),
independently of the chosen normalizing word. This gives divisibility
of the curvature difference by 288 directly from the diagrams.
For arborescent diagram exteriors the cyclic-cover argument below
identifies the multiples with Alexander coefficients. The manuscript's
surgery argument for arbitrary tangles has a wider scope.

**Uniqueness for tangles.** [RestrictCover](../topology/ArborescentTopology/RestrictCover.lean)
closes two standard covers of the same tangle using a common horizontal
cap, then restricts the comparison over the sphere to the two exteriors.
[PortSign](../topology/ArborescentTopology/PortSign.lean)
resolves the sign on the boundary using pairs of coordinate circles.
[TangleComparison](../topology/ArborescentTopology/TangleComparison.lean)
gives an equivariant homeomorphism over the tangle ball preserving the
entire torus marking. The result also compares covers of tangles
related by a relative isotopy.

**Infinite cyclic cover.** [CyclicLift](../topology/ArborescentTopology/CyclicLift.lean)
and [CyclicExterior](../topology/ArborescentTopology/CyclicExterior.lean)
construct the connected cover associated to integral abelianization for
every primitive diagram exterior. The image of its fundamental group is
the commutator subgroup. Every deck transformation is a unique translation
by an integer. The monodromy of a peripheral loop is the determinant of
its slope and the primitive column.
[CyclicChoice](../topology/ArborescentTopology/CyclicChoice.lean)
lifts homeomorphisms of the unmarked exterior, intertwining the deck
actions up to reversal. [CyclicComponents](../topology/ArborescentTopology/CyclicComponents.lean)
classifies the components after multiplying the period by any integer.
[CyclicWinding](../topology/ArborescentTopology/CyclicWinding.lean)
computes the restrictions of the period in a horizontal sum. For
denominators `a,b`, the absolute winding numbers on the two pieces and
their common annulus are `|b|, |a|, |ab|`. [UnrolledIndex](../topology/ArborescentTopology/UnrolledIndex.lean)
labels the components of each lifted cylinder and computes their cyclic
permutation, including the zero-winding case. At nonzero winding,
[UnrolledExact](../topology/ArborescentTopology/UnrolledExact.lean)
proves that every closed additive cocycle on a lifted annulus or
solid torus is exact. [LiftedSeam](../topology/ArborescentTopology/LiftedSeam.lean)
identifies the lifted intersection in the actual total space by closed
embeddings. [CyclicPieces](../topology/ArborescentTopology/CyclicPieces.lean)
applies this to a horizontal sum.

[Cohomology](../topology/ArborescentTopology/Cohomology.lean) forms the
rational vector spaces of locally constant functions and of closed
cocycles modulo exact cocycles. [MayerVietoris](../topology/ArborescentTopology/MayerVietoris.lean)
proves exactness from degree zero through the restrictions to the pieces
in degree one, using a connecting map built from differences of primitives
on the seam. [DeckSequence](../topology/ArborescentTopology/DeckSequence.lean)
proves that every map in this sequence intertwines the deck action.
[DeckComponents](../topology/ArborescentTopology/DeckComponents.lean)
identifies the degree-zero action as the cyclic permutation representation
and proves independence of the degree-one representation up to inversion
of the generator.

[ContractLift](../topology/ArborescentTopology/ContractLift.lean)
lifts local contractions to the cyclic cover. With this hypothesis,
[DualPeriods](../topology/ArborescentTopology/DualPeriods.lean)
identifies its rational degree-one cohomology with the rational characters
of its abelianized fundamental group. [AlexanderModule](../topology/ArborescentTopology/AlexanderModule.lean)
identifies that group with the abelianization of the commutator subgroup
of the exterior group. [MeridianAction](../topology/ArborescentTopology/MeridianAction.lean)
identifies deck pullback on cohomology with precomposition by conjugation
on this integral Alexander module. The order of composition of Lean paths
gives the convention `g ↦ m⁻¹ g m`. [DiagramAlexander](../topology/ArborescentTopology/DiagramAlexander.lean)
proves the formula for every peripheral slope of every primitive diagram
exterior.

[StaticRestriction](../topology/ArborescentTopology/StaticRestriction.lean)
and [StaticAnnulus](../topology/ArborescentTopology/StaticAnnulus.lean)
handle a zero denominator. The piece of winding zero and its seam then
have infinitely many components. Restriction to this seam gives an
isomorphism in degree one, so [StaticSum](../topology/ArborescentTopology/StaticSum.lean)
reduces the calculation to the other piece. For nonzero winding on both
sides, the exact sequence has finite-dimensional terms by induction.
[FiniteAlexander](../topology/ArborescentTopology/FiniteAlexander.lean)
proves that the rational dual of the Alexander module is finite
dimensional for every primitive diagram exterior.

[ExactPolynomial](../topology/ArborescentTopology/ExactPolynomial.lean)
proves the alternating product formula for characteristic polynomials
along the five-term exact sequence. [ShiftPolynomial](../topology/ArborescentTopology/ShiftPolynomial.lean)
calculates the polynomial of a cyclic permutation on `n` components as
`X^n − 1`. For nonzero winding, [SumPolynomial](../topology/ArborescentTopology/SumPolynomial.lean)
gives the resulting identity for the deck action of an actual sum. Write
`G(k) = 1 + … + X^(|k|−1)` and `P(k)` for the characteristic polynomial
at winding `k`. The two sides satisfy
`G(nb) G(na) P(n) = G(n) G(nab) P_left(nb) P_right(na)`.
[AlexanderNormalization](../topology/ArborescentTopology/AlexanderNormalization.lean)
proves that the polynomial has even degree, is reciprocal and takes value
one at one. [AlexanderAssembly](../topology/ArborescentTopology/AlexanderAssembly.lean)
computes its first two formal derivatives for all nonzero windings.
[AlexanderJet](../topology/ArborescentTopology/AlexanderJet.lean)
compares them with the first-order Jones column. Here the polynomial
is defined from the meridian acting on the dual of the abelianized
commutator subgroup. [SymmetricDelta](../topology/ArborescentTopology/SymmetricDelta.lean)
centres it by the monomial of half its degree and checks the symmetry
under inversion. [AlexanderInvariance](../topology/ArborescentTopology/AlexanderInvariance.lean)
proves independence of all the choices, even for homeomorphic exterior
spaces with unrelated boundary markings.

[AlexanderDerivative](../topology/ArborescentTopology/AlexanderDerivative.lean)
computes the first and second ordinary real derivatives at one.
[AlexanderIndex](../topology/ArborescentTopology/AlexanderIndex.lean)
defines `a2` as half the second derivative of the symmetric polynomial.
It proves that this is a nonnegative integer for these exteriors and
that every choice of normalizing word gives a difference of logarithmic
Jones derivatives equal to `24 * a2`. The reference gives `a2 = 1`.

[AlexanderSplice](../topology/ArborescentTopology/AlexanderSplice.lean)
proves that the curvature correction for the displayed cut is
`288 * a2(left) * a2(right)` for every connected determinant-one
presentation by two arborescent diagrams. It identifies the correction
with 288 times the correction in the degree-four wheel pairing.
This proof uses the actual exterior groups and requires no surgery or
signature input. The identification of the wheel pairing with the
connected LMO coefficient of the manifold still uses the paper.

[GroupOrder](../topology/ArborescentTopology/GroupOrder.lean) and
[IntrinsicOrder](../topology/ArborescentTopology/IntrinsicOrder.lean)
give the same order polynomial at every basepoint and for every loop
generating the abelianization. [ExteriorIndex](../topology/ArborescentTopology/ExteriorIndex.lean)
defines the coefficient for a space without any chosen diagram or
marking. [ExteriorSplice](../topology/ArborescentTopology/ExteriorSplice.lean)
proves the splice statement for any two compact Hausdorff standard
covers of tangles isotopic relative to the boundary to the given
arborescent diagrams. It matches the filled space to the cover of the
knot, checks the exchange of meridians and longitudes, and derives the
same correction from the two unmarked spaces.

**Fundamental groups.** [GluedLoops](../topology/ArborescentTopology/GluedLoops.lean)
extends compatible representations of the two fundamental groups over a closed
gluing. It uses path transport in discrete principal covers, with a choice of
trivializations that agree along the seam. Under the local extension and
connectivity hypotheses, [Amalgamation](../topology/ArborescentTopology/Amalgamation.lean)
uses Mathlib's group pushout to prove that both pieces inject on fundamental
groups whenever the seam injects into both.
[IncompressibleSeam](../topology/ArborescentTopology/IncompressibleSeam.lean)
specializes this to annular sums and torus fillings.

[TorusWords](../topology/ArborescentTopology/TorusWords.lean)
proves that the two explicit slope loops generate the full fundamental
group of the torus freely as an abelian group. The annular group is
generated by the angular loop. [AnnularRepresentation](../topology/ArborescentTopology/AnnularRepresentation.lean)
calculates the transverse loop of the sum by inserting a path along the
seam and its inverse. [TwoThree](../topology/ArborescentTopology/TwoThree.lean)
uses permutations of the integers of orders two and three whose product
has infinite order. This detects the transverse exponent in either
trefoil hand. An integral character detects the remaining angular exponent.
[TrefoilGroup](../topology/ArborescentTopology/TrefoilGroup.lean)
extends peripheral injectivity to connected sums by sending the second
group to the meridian of the first.
[SphereGroup](../topology/ArborescentTopology/SphereGroup.lean)
proves simple connectivity of the round three-sphere by gluing trivial
transport on the two balls. This rules out a spherical cover for any
member of the family.
[SeriesIrreducible](../topology/ArborescentTopology/SeriesIrreducible.lean)
also proves that every bicollared sphere in such a cover bounds a ball.

[Alternating](../topology/ArborescentTopology/Alternating.lean) and
[SeamCriterion](../topology/ArborescentTopology/SeamCriterion.lean)
apply Mathlib's reduced-word theorem for group pushouts. If each angular
loop has infinite order and neither transverse loop is a power of its
angular loop, the outer torus of the annular sum injects. Large rational
denominators give these conditions by Bézout's identity. Induction in
[TidyCovers](../topology/ArborescentTopology/TidyCovers.lean) propagates
them through every reduced nonrational expression, including arbitrary
markings. [ReducedTorus](../topology/ArborescentTopology/ReducedTorus.lean)
therefore gives an incompressible torus in every standard cover when
reduction exposes an edge between two nontrivial branches.

[TriangleTriple](../topology/ArborescentTopology/TriangleTriple.lean)
constructs a nontrivial representation of the triangle group for every
triple of orders at least two. The matrices act on complex coordinate
pairs modulo simultaneous sign. The trace recurrence and Mathlib's
complex exponential give the power relations.
[TriangleFilling](../topology/ArborescentTopology/TriangleFilling.lean)
lifts these actions to the exterior groups by their integral characters
and checks the reflected boundary identification. Consequently
[LargeTriple](../topology/ArborescentTopology/LargeTriple.lean)
excludes a simply connected standard cover for every reduced rational
triple, including the signed \((2,3,5)\) triples.

[NormalCircle](../topology/ArborescentTopology/NormalCircle.lean) and
[VerticalTransport](../topology/ArborescentTopology/VerticalTransport.lean)
prove that normal generation by the annulus core descends through a
horizontal sum and implies simple connectivity after vertical filling.
[SimpleCuts](../topology/ArborescentTopology/SimpleCuts.lean) uses these
facts at a vertical cut. Induction on the entire marked reduction now
shows that simple connectivity forces an empty forest.
[SimpleClassification](../topology/ArborescentTopology/SimpleClassification.lean)
identifies a signed monomial bracket, a trivial reduction and zero
connected tensor value with the ambient unknot in both directions.
[SphereCriterion](../topology/ArborescentTopology/SphereCriterion.lean)
proves that a standard cover of a presented link is simply connected
exactly when it is homeomorphic to the round three-sphere, exactly
when the branch set is an unknot. The equivalence of simple connectivity
and a spherical homeomorphism type also holds for the stated product
trees and cut systems without a supplied branch presentation.

**Tensor level one.** [LevelTrace](../topology/ArborescentTopology/LevelTrace.lean)
reduces any standard cover of a marked closure at level one to one
of two signed triple covers or four ordered choices of trefoil hands.
The reduction discards only summands with a proved ambient unknot
isotopy. [TrefoilChart](../topology/ArborescentTopology/TrefoilChart.lean)
tracks both peripheral directions through the balanced twists.
[LevelEdge](../topology/ArborescentTopology/LevelEdge.lean) proves that the
seam exchanges these directions. [EdgeTranslation](../topology/ArborescentTopology/EdgeTranslation.lean)
extends the residual translation across a collar.
[BothHands](../topology/ArborescentTopology/BothHands.lean) realizes each
splice by exteriors of actual \(T(2,3)\) curves in the round sphere.
[LevelModels](../topology/ArborescentTopology/LevelModels.lean) proves
the converse for each of the six sign choices.

[MirrorTriple](../topology/ArborescentTopology/MirrorTriple.lean) and
[MirrorHands](../topology/ArborescentTopology/MirrorHands.lean) lift
reflection to homeomorphisms of the covers.
[TrefoilSurgery](../topology/ArborescentTopology/TrefoilSurgery.lean)
constructs the trefoil exterior in the round sphere, identifies its
preferred longitude by the actual map on abelianized fundamental
groups, and exhibits the old and new meridian disks of slopes
\((1,0)\) and \((1,1)\) in the chosen basis.
[SurgeryCover](../topology/ArborescentTopology/SurgeryCover.lean)
identifies the signed triple covers with that explicit surgery.
[ThreeModels](../topology/ArborescentTopology/ThreeModels.lean)
proves that a compact Hausdorff space admits a marked presentation
of tensor level one exactly when it is homeomorphic to this surgery
or to one of the two remaining splices. Each splice has an
incompressible torus. [ThreeDistinct](../topology/ArborescentTopology/ThreeDistinct.lean)
distinguishes all three unoriented models. The invariance of the tensor
under arbitrary changes of presentation remains open.

**Group of the exceptional cover.** [SewnGenerators](../topology/ArborescentTopology/SewnGenerators.lean)
proves generation by the two sides of a sewn space, using transport of
subsets along paths. [BinaryGenerators](../topology/ArborescentTopology/BinaryGenerators.lean)
applies this to the actual fundamental group of the \(2,3,5\) cover
and obtains generators satisfying \(a^3=b^5=(ab)^2\).
[TriangleTable](../topology/ArborescentTopology/TriangleTable.lean) and
[TriangleOrder](../topology/ArborescentTopology/TriangleOrder.lean)
bound the order by 120 using twelve cyclic cosets.
[BinaryFive](../topology/ArborescentTopology/BinaryFive.lean) uses
Mathlib's transvection induction and order formula for \(\mathrm{SL}(2,5)\).
[BinaryQuotient](../topology/ArborescentTopology/BinaryQuotient.lean)
extends these explicit matrices to a surjective representation.
[SurgeryGroup](../topology/ArborescentTopology/SurgeryGroup.lean)
therefore proves that the surgery group is isomorphic to \(\mathrm{SL}(2,5)\)
at every basepoint. [LevelGroups](../topology/ArborescentTopology/LevelGroups.lean)
proves that the finite-group case at tensor level one is precisely
this surgery and both splices have infinite group. It also recovers
the surgery and the group directly from a connected determinant-one
presentation of curvature 48.

**Finite fundamental groups without a level assumption.**
[FiniteSplit](../topology/ArborescentTopology/FiniteSplit.lean)
constructs an element of infinite order in a quotient if neither side
of a vertical cut has simply connected cover.
[TriangleCommutator](../topology/ArborescentTopology/TriangleCommutator.lean)
and [FiniteTriple](../topology/ArborescentTopology/FiniteTriple.lean)
rule out the hyperbolic triangle cases by an explicit growing
commutator. Coprimality leaves only the orders \(2,3,5\).
[FiniteTrace](../topology/ArborescentTopology/FiniteTrace.lean)
carries this through the reductions, also excluding reduced edges
by the torus injection. [FiniteCriterion](../topology/ArborescentTopology/FiniteCriterion.lean)
shows that for any presented branch set the following are equivalent.

* The branch set is ambient isotopic to a signed \((2,3,5)\) factor.
* The standard cover is homeomorphic to the specified trefoil surgery.
* Its fundamental group is isomorphic to \(\mathrm{SL}(2,5)\).

[FiniteLevels](../topology/ArborescentTopology/FiniteLevels.lean)
proves \(|\pi_1 W|=1+119\,\mathrm{LMO.connected}(z)\) for every
marked trace of a finite-group cover. Thus this tensor is independent
of the branch set, presentation, markings and trace in that case.
[FiniteGraph](../topology/ArborescentTopology/FiniteGraph.lean)
derives the sphere or trefoil surgery alternative from a cut system on
a closed three-manifold with finite perfect fundamental group and proves
the converse. The tensor computation still requires comparison with
the topological LMO series.

**The converse at curvature 48.** [TraceWinds](../topology/ArborescentTopology/TraceWinds.lean)
expresses the winding action as an integer power of a permutation of
jet columns. [Jet235](../topology/ArborescentTopology/Jet235.lean)
evaluates the rational triple in all orders and signs.
[TraceCurvature](../topology/ArborescentTopology/TraceCurvature.lean)
proves \(\kappa=48\,\mathrm{LMO.connected}(z)\) for any
determinant-one knot presentation whose trace has only \((2,3,5)\)
triples and empty components. No vertex curvature is assumed.
[GapConverse](../topology/ArborescentTopology/GapConverse.lean) proves
that for **every** Conway presentation of a given link, being connected
with determinant one and curvature 48 is equivalent to being a signed
\((2,3,5)\) factor. This test is invariant under ambient isotopy.
The argument uses the fundamental group of the standard cover and
does not require general Jones invariance.

**Free products and vertical cuts.**
[ReducedWords](../topology/ArborescentTopology/ReducedWords.lean),
[StraightWords](../topology/ArborescentTopology/StraightWords.lean),
[ShortConjugate](../topology/ArborescentTopology/ShortConjugate.lean)
and [TorsionPairs](../topology/ArborescentTopology/TorsionPairs.lean)
use Mathlib's reduced words for a free product. [FreeFactors](../topology/ArborescentTopology/FreeFactors.lean)
proves that three properties of finite groups pass to free products
and subgroups. Commuting pairs have an integral relation, centralizers
of infinite-order elements are abelian, and when \(a,b,ab\) have finite
order, so does their commutator.
[AnnularMaps](../topology/ArborescentTopology/AnnularMaps.lean) and
[FillingMaps](../topology/ArborescentTopology/FillingMaps.lean)
identify the maps on actual based loops.
[VerticalProduct](../topology/ArborescentTopology/VerticalProduct.lean)
proves the free product universal property for the group of the
vertical filling of a horizontal sum, with factors the two separately
filled groups. [FreeJoin](../topology/ArborescentTopology/FreeJoin.lean)
deduces an isomorphism with Mathlib's free product and multiplicativity
of representation counts. [GroupRestrictions](../topology/ArborescentTopology/GroupRestrictions.lean)
and [RestrictedTriple](../topology/ArborescentTopology/RestrictedTriple.lean)
exclude both an injected torus group and a hyperbolic triangle under
the three properties above, without a finiteness hypothesis.

**Detecting the lower equality by the cover group.**
[RecognizeTrace](../topology/ArborescentTopology/RecognizeTrace.lean)
proves that the three restrictions above hold for the standard cover
exactly when the trace has only empty components and \((2,3,5)\)
triples. [IntrinsicCounts](../topology/ArborescentTopology/IntrinsicCounts.lean)
then proves, with \(G=\mathrm{SL}(2,5)\), that
\[
  \#\operatorname{Hom}(\pi_1 W,G)
    = \#\operatorname{End}(G)^{\,\mathrm{LMO.connected}(z)}.
\]
[RepresentationCounts](../topology/ArborescentTopology/RepresentationCounts.lean)
checks that the base is greater than one. This proves independence
of all marked tensor presentations in this class, including the cases
of infinite fundamental group. For a connected determinant-one diagram
and a trace with the computed curvature, the lower equality
\(\kappa=48\,\mathrm{LMO.connected}(z)\) is equivalent to the three
group conditions. In this case every trace gives that same equality.

**Embedded signed sums.** [BandLift](../topology/ArborescentTopology/BandLift.lean)
and [CapCollar](../topology/ArborescentTopology/CapCollar.lean)
match standard covers on an equivariant torus collar by a local period
comparison. [Uncap](../topology/ArborescentTopology/Uncap.lean)
cuts a collared tangle out of the cover of its vertical closure even
when no Conway expression for that tangle is given.
[SumCover](../topology/ArborescentTopology/SumCover.lean)
proves that a signed sum with \(n\) factors in the sense of
[Sum235](../topology/ArborescentTopology/SignedFactors.lean)
has cover group the free product of \(n\) copies of \(\mathrm{SL}(2,5)\).
[SumCriterion](../topology/ArborescentTopology/SumCriterion.lean)
proves the converse for presented links, uniqueness of \(n\) even
without a presentation, and for every Conway presentation of such
a sum the single-cycle and determinant-one conditions, curvature
\(48n\), tensor \(n\) for every trace, and \(c\le 10n\).
[ProjectionSharp](../topology/ArborescentTopology/ProjectionSharp.lean)
upgrades this to \(c=10n\). Both the lower tensor equality and
crossing equality are equivalent to this geometric sum condition.
The [torus knot characterization](../topology/ArborescentTopology/TorusEquality.lean)
allows \(T(3,5)\) up to mirror in place of each signed pretzel.
The comparison with the topological LMO series remains open in Lean.

**Counting representations in \(A_5\).** [EvenPermutations](../topology/ArborescentTopology/EvenPermutations.lean)
and [FiveCycle](../topology/ArborescentTopology/FiveCycle.lean)
study factorizations of a five-cycle into an involution and a three-cycle.
[FiveChoices](../topology/ArborescentTopology/FiveChoices.lean)
proves that their number is a positive multiple of five, independent
of the five-cycle. [FiveLift](../topology/ArborescentTopology/FiveLift.lean)
and [HandCounts](../topology/ArborescentTopology/HandCounts.lean)
show that the coefficient of the first residue class in
\((1+cz)^p(1+cz^{-1})^{n-p}\) modulo \(z^5-1\) determines \(p\)
at fixed \(n\), where \(c\) is this multiplicity. These are the
algebraic ingredients for counting representations of the examples.

[MovePeripheral](../topology/ArborescentTopology/MovePeripheral.lean)
computes the action of an affine change of coordinates on the two
peripheral loops, including the change of basepoint.
[PeripheralWords](../topology/ArborescentTopology/PeripheralWords.lean)
and [TwoThreeBasis](../topology/ArborescentTopology/TwoThreeBasis.lean)
derive two generators and one defining relation for both trefoil
exterior groups. They give the meridian and longitude as explicit
words in these generators, including the sign and the three turns
on the partner in the splice.

[HandImages](../topology/ArborescentTopology/HandImages.lean),
[HandFibers](../topology/ArborescentTopology/HandFibers.lean) and
[HandRecursion](../topology/ArborescentTopology/HandRecursion.lean)
count representations with each possible boundary value.
[AnnularChoices](../topology/ArborescentTopology/AnnularChoices.lean)
and [SeriesCounts](../topology/ArborescentTopology/SeriesCounts.lean)
give the recursion on the left exterior. [FillingChoices](../topology/ArborescentTopology/FillingChoices.lean)
proves that compatible representations of the two exteriors extend
uniquely. [SpliceChoices](../topology/ArborescentTopology/SpliceChoices.lean)
shows that every nontrivial representation sends both meridians to
the same five-cycle. Thus [SeriesSeparation](../topology/ArborescentTopology/SeriesSeparation.lean)
counts all homomorphisms from the fundamental group of any standard
double cover of \(K_{n,p}\) into \(A_5\). The result is one plus
the coefficient above times \(c\) times the number of five-cycles.
This distinguishes all \(n+1\) cover groups at fixed \(n\), and
therefore distinguishes the knots under all ambient homeomorphisms.
At \(n=1\) it distinguishes the two trefoil splices.

[CycleNumbers](../topology/ArborescentTopology/CycleNumbers.lean)
counts 60 even permutations and 24 five-cycles. [ScoreGrowth](../topology/ArborescentTopology/ScoreGrowth.lean)
bounds every cyclic coefficient below by \(6^{n-4}\) for \(n\ge4\).
The representation count therefore exceeds \(120\cdot 6^{n-4}\).
A projection with \(k+1\) crossings bounds it above by
\(60^{\lfloor k/2\rfloor}\). [SeriesCrossings](../topology/ArborescentTopology/SeriesCrossings.lean)
deduces \(6n/7\le c(K_{n,p})\le11(n+1)\) for every \(0\le p\le n\)
with \(n>0\). This establishes linear growth independently of Jones
invariance.

[StateLoops](../topology/ArborescentTopology/StateLoops.lean)
describes the circuits of any resolution of a cyclic traversal by
pairing its edges at the crossings. [TwoResolutions](../topology/ArborescentTopology/TwoResolutions.lean)
proves that two states on a projection with \(c>0\) crossings, differing
at \(d\) crossings, have at most \(2c+2-d\) circuits in total.
Give each circuit one binary label. The labels of both states can
be recovered from two initial values, the parity of the two label
changes at each crossing and one further bit at each crossing where
the states agree. [StateDegrees](../topology/ArborescentTopology/StateDegrees.lean)
uses this injection to bound the span by \(4c\) in \(A\) and \(c\)
in \(t\), for every choice of crossing signs.
[ProjectionSpan](../topology/ArborescentTopology/ProjectionSpan.lean)
applies this to the traversal of a spherical projection. For \(p=n\)
it gives \(7n+6\le c\) for any projection reading the computed
polynomial. The ambient comparison below transports both end
coefficients to a minimum projection.

[LabelRules](../topology/ArborescentTopology/LabelRules.lean) and
[LabelCounts](../topology/ArborescentTopology/LabelCounts.lean) compare
continuous binary labelings across closed seams. A space partitioned
into \(m\) compact connected pieces has exactly \(2^m\) such labelings.
[PuncturedStrands](../topology/ArborescentTopology/PuncturedStrands.lean)
cuts each crossing at the two distinct points above it and imposes
the smoothing constraints at the strand ends. [TraversalGaps](../topology/ArborescentTopology/TraversalGaps.lean)
and [LabeledGaps](../topology/ArborescentTopology/LabeledGaps.lean)
identify the intervals of the parametrized knot and show that their
binary labels are exactly the continuous labels on the cut knot.
[CrossingNames](../topology/ArborescentTopology/CrossingNames.lean) and
[TraversalTips](../topology/ArborescentTopology/TraversalTips.lean)
align strand ends with incoming and outgoing visits, allowing both
traversal directions on each strand and either height order.
[CircuitLabels](../topology/ArborescentTopology/CircuitLabels.lean)
constructs the bijection with labels on the smoothing circuits.

[BasicLabels](../topology/ArborescentTopology/BasicLabels.lean),
[TileStrands](../topology/ArborescentTopology/TileStrands.lean) and
[TileLabels](../topology/ArborescentTopology/TileLabels.lean) compare
the two smoothings of a projected crossing with the horizontal and
vertical tangle resolutions. They prove existence and uniqueness
of the labels extending each compatible assignment at the four ends.
[AssembleLabels](../topology/ArborescentTopology/AssembleLabels.lean)
glues these comparisons along shared points of the ball boundaries.
[DrawingLabels](../topology/ArborescentTopology/DrawingLabels.lean)
and [DrawingSums](../topology/ArborescentTopology/DrawingSums.lean)
carry the labels and weights through every diagram operation.
[DrawingClosure](../topology/ArborescentTopology/DrawingClosure.lean)
then proves that for each state of a single cycle with crossings,
the number of traversal circuits is exactly the number of connected
components of the smoothed subset in the round sphere.

[TraversalArrows](../topology/ArborescentTopology/TraversalArrows.lean)
and [PortArrows](../topology/ArborescentTopology/PortArrows.lean)
recover boundary arrows from the orientation of the embedded circle.
Two pieces meeting in finitely many points cannot contain the same
one-sided interval at a common endpoint. [WeightedArrows](../topology/ArborescentTopology/WeightedArrows.lean)
and [JoinedArrows](../topology/ArborescentTopology/JoinedArrows.lean)
propagate this condition through sums and reparametrizations.
[TraversalWrithe](../topology/ArborescentTopology/TraversalWrithe.lean)
proves that the crossing weights of the oriented resolution sum to the
diagram writhe. [TraversalPolynomial](../topology/ArborescentTopology/TraversalPolynomial.lean)
proves coefficientwise equality between the normalized traversal and
the polynomial computed by the Conway state sum, for the signs
transported from the tiles. [DrawingSpan](../topology/ArborescentTopology/DrawingSpan.lean)
gives the resulting span bound for every connected Conway presentation,
including zero crossings. The predicate `Reads` here allows a choice
of signs. The next step recovers these signs from the projection itself.

[PlaneSense](../topology/ArborescentTopology/PlaneSense.lean) and
[PlaneParity](../topology/ArborescentTopology/PlaneParity.lean)
construct a planar homeomorphism's degree from the angular displacement
of ordered pairs of distinct points. This degree is multiplicative and
always \(1\) or \(-1\). [LocalSense](../topology/ArborescentTopology/LocalSense.lean)
allows its calculation on a small circle. [ChartParity](../topology/ArborescentTopology/ChartParity.lean)
computes it for the projected tile, the two halves, the quarter turn,
each offset and the two square charts.

[AxisSense](../topology/ArborescentTopology/AxisSense.lean) and
[AxisCharts](../topology/ArborescentTopology/AxisCharts.lean)
prove that any two charts aligned with the two directed strands have
the same degree. [AxisSwap](../topology/ArborescentTopology/AxisSwap.lean)
computes the degree after orienting and ordering the two axes.
[AxisReading](../topology/ArborescentTopology/AxisReading.lean)
constructs a chart at every crossing of a regular projection. Its
degree and hemisphere determine the sign used by `Sense.normalized`.

[TileCharts](../topology/ArborescentTopology/TileCharts.lean) and
[HemisphereCharts](../topology/ArborescentTopology/HemisphereCharts.lean)
track the upper strands and charts through the entire drawing.
[ReadingSigns](../topology/ArborescentTopology/ReadingSigns.lean)
identifies the resulting signs with the transported weights.
[`Bracket.display`](../topology/ArborescentTopology/DrawingSigns.lean)
produces a regular projection of each connected Conway presentation
on which every numbering and traversal gives exactly its polynomial.
`family_support` gives span \(7n+6\) on these projections of \(K_{n,n}\)
for positive \(n\). The minimum crossing bound follows from
`Screen.family_lower` below.

[CircleChange](../topology/ArborescentTopology/CircleChange.lean)
lifts every change of parameter to a strictly increasing or strictly
decreasing real function. Reversal changes the two directed axes
together, preserving the crossing sign. [CircleNames](../topology/ArborescentTopology/CircleNames.lean)
shows that every other numbering and traversal gives the same
successor permutation up to conjugation and reversal.
[CircuitChange](../topology/ArborescentTopology/CircuitChange.lean)
constructs the corresponding bijections on smoothing circuits.
Thus [SphericalJones](../topology/ArborescentTopology/SphericalJones.lean)
defines `Projection.polynomial` for a regular spherical projection
of any embedded circle, and proves its independence of all those
choices, its span bound, and its agreement with the Jones state sum
for Conway diagrams on the projected embeddings above.

[LaurentTests](../topology/ArborescentTopology/LaurentTests.lean)
and [CircleTests](../topology/ArborescentTopology/CircleTests.lean)
recover every coefficient by interpolation after setting \(x=-A^{-2}\).
[ColorTests](../topology/ArborescentTopology/ColorTests.lean) gives each
edge one of \(M\) colors. Each circuit has a free color choice, so for
\(M=x+x^{-1}\) the normalized state sum times \(M\) equals a sum of
products of local crossing weights. [Palette](../topology/ArborescentTopology/Palette.lean)
constructs infinitely many such tests, also covering the empty list
of crossings. [CrossingTensor](../topology/ArborescentTopology/CrossingTensor.lean)
and [TwoCrossings](../topology/ArborescentTopology/TwoCrossings.lean)
prove the curl and bigon identities with fixed boundary colors.
[ThreeOperators](../topology/ArborescentTopology/ThreeOperators.lean)
proves the braid relation on arbitrary functions of three colors.
[TriangleTensor](../topology/ArborescentTopology/TriangleTensor.lean)
deduces the six-terminal identity, including all strand directions
and both hands.

[ColorNetworks](../topology/ArborescentTopology/ColorNetworks.lean)
encodes a traversal by wires and signed crossings.
[NetworkCuts](../topology/ArborescentTopology/NetworkCuts.lean)
sums over the internal edges of a move with arbitrary exterior
connections. [NetworkMoves](../topology/ArborescentTopology/NetworkMoves.lean)
proves invariance under the relation `Move`, generated by the three local
replacements, their inverses, and changes of wire names, subdivision,
order and orientation. [NetworkReadings](../topology/ArborescentTopology/NetworkReadings.lean)
relates any two readings of the same regular knot projection.
[ProjectionMoves](../topology/ArborescentTopology/ProjectionMoves.lean)
proves coefficientwise invariance for any sequence of those moves.
For \(K_{n,n}\), every cyclic diagram reachable from the displayed
projection has at least \(7n+6\) crossings. The proof of `ReidemeisterProperty` itself,
which asks for a move sequence between arbitrary projections, is open.
The argument below proves equality of polynomials directly and does
not assume this property.

[LaurentSums](../topology/ArborescentTopology/LaurentSums.lean)
and [NetworkLaurent](../topology/ArborescentTopology/NetworkLaurent.lean)
recover integral Laurent functions for arbitrary finite networks,
including disconnected ones. [LaurentOrders](../topology/ArborescentTopology/LaurentOrders.lean)
and [LaurentDivision](../topology/ArborescentTopology/LaurentDivision.lean)
show that all orders at \(x=1\) determine the function. At an integer
\(z\ge3\), denominators are powers of \(z\), coprime to \(z-1\).
Divisibility by all powers of \(x-1\) therefore forces the value at
\(z\) to vanish. [NetworkSkein](../topology/ArborescentTopology/NetworkSkein.lean)
proves the skein identity and divisibility by \((x-1)^r\) of each
alternating difference at \(r\) crossings.
[NetworkJets](../topology/ArborescentTopology/NetworkJets.lean)
and [SquaredTests](../topology/ArborescentTopology/SquaredTests.lean)
recover all the projected coefficients from the orders, up to a global
sign when comparing squares. [ClaspTests](../topology/ArborescentTopology/ClaspTests.lean)
gives another sufficient condition for transporting coefficients.
Compare two link diagrams differing at a crossing whose oriented
smoothing reduces to a single circle. Agreement of their values
divided by the squared knot value through one extra order recovers
the corresponding order of the square. The existence of such
comparisons under ambient isotopy is a separate geometric problem.

[AlternatingEdges](../topology/ArborescentTopology/AlternatingEdges.lean)
and [KnotsAtOne](../topology/ArborescentTopology/KnotsAtOne.lean)
resolve the sign at \(x=1\) for any cyclic diagram. In the two-color
model the only contributing assignments alternate, and each contributes
one. The value including the free circle factor is therefore two.
[RationalOrders](../topology/ArborescentTopology/RationalOrders.lean)
and [DifferenceCubes](../topology/ArborescentTopology/DifferenceCubes.lean)
extend the order estimates to quotients with denominators nonzero at
one. [SwitchCubes](../topology/ArborescentTopology/SwitchCubes.lean)
and [LinkDifferences](../topology/ArborescentTopology/LinkDifferences.lean)
give the finite difference estimate for the quotient of a two-component
link value by the product of the two knot values. Each crossing switch
may disappear on restriction to a component. Diagram moves are allowed
at each vertex of the cube. This approach to topological comparison
is motivated by [Melikhov's finite type argument](https://arxiv.org/abs/2406.09331).

[ColorBalance](../topology/ArborescentTopology/ColorBalance.lean)
and [ColorSymmetry](../topology/ArborescentTopology/ColorSymmetry.lean)
prove that any two-ended diagram with balanced incidence has a scalar
multiple of the identity as its boundary tensor. This gives
[LocalKnotRatio](../topology/ArborescentTopology/LocalKnotRatio.lean),
which cancels a local knot inserted on one component of the link.
[SwitchTransport](../topology/ArborescentTopology/SwitchTransport.lean)
proves that a comparison of cubes by diagram moves, local insertions
and further crossing switches preserves the alternating difference
through the prescribed order. [ClaspTransport](../topology/ArborescentTopology/ClaspTransport.lean)
deduces equality of the projected polynomials if such comparisons
exist at every order for the two clasp resolutions. This criterion is
entirely diagrammatic. The argument below uses the two-component
quotient to obtain the geometric comparison.

[MotionBounds](../topology/ArborescentTopology/MotionBounds.lean),
[NestedArcs](../topology/ArborescentTopology/NestedArcs.lean) and
[MotionTime](../topology/ArborescentTopology/MotionTime.lean) give
uniform control along a continuous family of embeddings of two circles
in a metric space. For any prescribed finite depth, a small ball
meets the curve only in a specified parameter interval whose image
lies in the next larger ball. The estimates allow small perturbations
and nearby times. [CircleMesh](../topology/ArborescentTopology/CircleMesh.lean)
and [CyclicWindows](../topology/ArborescentTopology/CyclicWindows.lean)
identify the sampled intervals as consecutive runs with one entry
and one exit. [MotionShells](../topology/ArborescentTopology/MotionShells.lean)
and [GridControl](../topology/ArborescentTopology/GridControl.lean)
prove the same control in three-space for entire rectangular boxes
between perturbed samples of adjacent points, uniformly for all
sufficiently fine meshes.

[GenericSamples](../topology/ArborescentTopology/GenericSamples.lean)
chooses points with all three coordinates separately injective.
[GridSteps](../topology/ArborescentTopology/GridSteps.lean) and
[GridPaths](../topology/ArborescentTopology/GridPaths.lean) connect
any sufficiently close samples of the two ends of an isotopy by changing
one vertex at a time. [GridRoute](../topology/ArborescentTopology/GridRoute.lean)
joins each consecutive pair by a horizontal and a vertical run in
projection, adjusting depth near their common corner.
[GridIntersection](../topology/ArborescentTopology/GridIntersection.lean),
[MeshPieces](../topology/ArborescentTopology/MeshPieces.lean) and
[GridRealize](../topology/ArborescentTopology/GridRealize.lean) prove
that this gives a closed embedding of the two source circles into
three-space. [GridChains](../topology/ArborescentTopology/GridChains.lean)
and [GridApproximation](../topology/ArborescentTopology/GridApproximation.lean)
prove uniform approximation of both ends of any continuous family of
such embeddings. The approximations are joined by finitely many
replacements with the prescribed depth of nested neighborhoods.
The vertex replacements may change crossings. The comparison through
each prescribed order is proved below in WindowTransport.

[GridHits](../topology/ArborescentTopology/GridHits.lean),
[GridDoubles](../topology/ArborescentTopology/GridDoubles.lean) and
[GridFibers](../topology/ArborescentTopology/GridFibers.lean) identify
the projected double points by strict coordinate inequalities and
prove the exact two-point fiber formula for each retained sublink.
[GridVisits](../topology/ArborescentTopology/GridVisits.lean) computes
their parameter values. [PairOrder](../topology/ArborescentTopology/PairOrder.lean)
and [PairGauss](../topology/ArborescentTopology/PairGauss.lean) order
the visits separately on each circle and include the free color of
each circle without crossings. [GridNetwork](../topology/ArborescentTopology/GridNetwork.lean)
uses the projected direction determinant and actual heights to
construct the three networks. The individual knot readings agree
with the cyclic networks used for the span theorem.
[GaussSwitches](../topology/ArborescentTopology/GaussSwitches.lean)
and [GridSwitches](../topology/ArborescentTopology/GridSwitches.lean)
prove the alternating difference estimate for these networks under
any list of crossing switches, with deletions on either component.
[GridResolve](../topology/ArborescentTopology/GridResolve.lean)
reduces changes of crossing assignments to single switches and gives
the order bound when enough sites are already unresolved.

[GaussOrder](../topology/ArborescentTopology/GaussOrder.lean)
and [GaussNames](../topology/ArborescentTopology/GaussNames.lean)
give invariance under changes preserving the cyclic order on both
components. [VisitRanks](../topology/ArborescentTopology/VisitRanks.lean),
[GridPositions](../topology/ArborescentTopology/GridPositions.lean)
and [GridStretch](../topology/ArborescentTopology/GridStretch.lean)
apply this to all order-preserving changes of plane coordinates.
[AdjacentRanks](../topology/ArborescentTopology/AdjacentRanks.lean),
[GridCoordinates](../topology/ArborescentTopology/GridCoordinates.lean),
[GridAdjacent](../topology/ArborescentTopology/GridAdjacent.lean) and
[GridDecompose](../topology/ArborescentTopology/GridDecompose.lean)
split each vertex replacement into single coordinate changes passing
at most one other coordinate at a time. [GridContact](../topology/ArborescentTopology/GridContact.lean)
locates each crossing switch during a pure depth change inside the
specified neighborhoods. [GridRules](../topology/ArborescentTopology/GridRules.lean)
and [GridTransport](../topology/ArborescentTopology/GridTransport.lean)
reduce the comparison along a continuous isotopy in three-space to
two local assertions and a condition at each end. The assertions
are invariance through the specified order under a switch inside
nested neighborhoods and under an adjacent planar exchange. The end
condition asks for arbitrarily close samples reading the prescribed
diagram up to moves and local knots on every sufficiently fine mesh.
Both local assertions are proved below.

[GridAttachments](../topology/ArborescentTopology/GridAttachments.lean)
shows that for an exchange, adjusting the signs at the attaching ends
of rows or columns changes only crossings with a common point of the
three prescribed neighborhoods. [GaussReverse](../topology/ArborescentTopology/GaussReverse.lean)
reverses both component traversals. [GridRotation](../topology/ArborescentTopology/GridRotation.lean),
[TurnVisits](../topology/ArborescentTopology/TurnVisits.lean) and
[TurnNetwork](../topology/ArborescentTopology/TurnNetwork.lean)
prove that a quarter-turn combined with this reversal interchanges
the row and column conventions, including the adjusted signs.
[ColumnRule](../topology/ArborescentTopology/ColumnRule.lean)
reduces the planar assertion to the local switch rule and a single
diagram identity for two adjacent columns with the adjusted signs.
The following derivation proves that identity by diagram moves.

[OpenNetwork](../topology/ArborescentTopology/OpenNetwork.lean)
defines equivalence of diagram pieces by derivations in every
exterior, allowing the same edge name at multiple boundary points.
[NetworkAssembly](../topology/ArborescentTopology/NetworkAssembly.lean)
proves that this relation is preserved under joining pieces and
making shared edges internal. [OpenMoves](../topology/ArborescentTopology/OpenMoves.lean)
and [NetworkWires](../topology/ArborescentTopology/NetworkWires.lean)
give all three moves, wire contraction and wire reversal for these
pieces.

[StripGates](../topology/ArborescentTopology/StripGates.lean)
separates the heights of the two strands from their directions.
[StripThrough](../topology/ArborescentTopology/StripThrough.lean)
handles the third move in all six height orders, and
[StripEnd](../topology/ArborescentTopology/StripEnd.lean) gives
the two cancellations and the two curls at endpoints.
[PatchWires](../topology/ArborescentTopology/PatchWires.lean) contracts
internal edges in a numbered patch. [StripRow](../topology/ArborescentTopology/StripRow.lean)
describes the exchange at a horizontal cut across two columns.
[StripStraight](../topology/ArborescentTopology/StripStraight.lean),
[StripEmpty](../topology/ArborescentTopology/StripEmpty.lean),
[StripAttach](../topology/ArborescentTopology/StripAttach.lean) and
[StripJoin](../topology/ArborescentTopology/StripJoin.lean)
prove the row identities for empty cells, a single attaching end
and a horizontal segment joining the columns.
[StripFlip](../topology/ArborescentTopology/StripFlip.lean)
allows either column to be the first in these identities.

[RowBoundary](../topology/ArborescentTopology/RowBoundary.lean)
puts back the two cuts and the horizontal subdivision.
[PatchExterior](../topology/ArborescentTopology/PatchExterior.lean)
and [RowMove](../topology/ArborescentTopology/RowMove.lean)
certify replacement in a network whose other gates avoid the six
internal names of that row. [StripScan](../topology/ArborescentTopology/StripScan.lean)
and [StripSweep](../topology/ArborescentTopology/StripSweep.lean)
compose the replacements through any finite sequence of rows with
matching exchanges at adjacent cuts and disjoint internal names.
This proves the strip identity for the indicated tile networks.
Applying it to the two readings of a rectangular projection requires
checking the row conditions and relating the wires to the cyclic
order of visits.

[StripActivity](../topology/ArborescentTopology/StripActivity.lean)
specializes the patch identities to active and inactive strands.
[GridTile](../topology/ArborescentTopology/GridTile.lean) and
[GridCut](../topology/ArborescentTopology/GridCut.lean) determine
the tiles and the vertical strands at each cut from the sample points.
[GridColumns](../topology/ArborescentTopology/GridColumns.lean),
[GridHorizontal](../topology/ArborescentTopology/GridHorizontal.lean)
and [GridRowTypes](../topology/ArborescentTopology/GridRowTypes.lean)
compute the changed horizontal intersections and prove that the
other columns are unchanged. [GridRowSlide](../topology/ArborescentTopology/GridRowSlide.lean)
checks every row of a grid. [GridEnumeration](../topology/ArborescentTopology/GridEnumeration.lean)
and [GridRowChain](../topology/ArborescentTopology/GridRowChain.lean)
give matching exchanges in increasing height order, with trivial
exchanges at both outer cuts. [GridHeights](../topology/ArborescentTopology/GridHeights.lean)
checks the adjusted crossing choices. To recover the statement about
the grid readings one also needs the exterior wires and contraction
of the subdivided edges to their Gauss names.

[GridNeighbors](../topology/ArborescentTopology/GridNeighbors.lean)
splits the ordered list at the exchanged pair. [StripLines](../topology/ArborescentTopology/StripLines.lean)
and [GridBoard](../topology/ArborescentTopology/GridBoard.lean)
join neighboring cells by explicit wires. [GridPanel](../topology/ArborescentTopology/GridPanel.lean),
[GridBorder](../topology/ArborescentTopology/GridBorder.lean) and
[GridOutside](../topology/ArborescentTopology/GridOutside.lean)
identify the common exterior and prove separation of names.
[GridBoardMove](../topology/ArborescentTopology/GridBoardMove.lean)
proves the exchange for these full networks.
[GridReduction](../topology/ArborescentTopology/GridReduction.lean)
handles the degenerate case where no third column is available,
and reduces the column rule to a single contraction statement
for a fixed grid.

[WireLabels](../topology/ArborescentTopology/WireLabels.lean)
and [WireContraction](../topology/ArborescentTopology/WireContraction.lean)
derive simultaneous contraction of all wires when a surjective
labeling identifies exactly their connected classes. The proof
eliminates one endpoint at a time by elementary moves.
[GridGates](../topology/ArborescentTopology/GridGates.lean)
shows that the remaining gates are indexed without repetition
by the double points. [GridPorts](../topology/ArborescentTopology/GridPorts.lean)
verifies both directions and the sign at each double point.
The labeling condition asks that incoming and outgoing
names agree with the cyclic order and that components without
crossings receive one independent name each.

[LastVisit](../topology/ArborescentTopology/LastVisit.lean) and
[LastOrder](../topology/ArborescentTopology/LastOrder.lean) label
cuts by the last visit in cyclic order, with a separate label on each
unmarked component. [GridLeg](../topology/ArborescentTopology/GridLeg.lean),
[GridPrefix](../topology/ArborescentTopology/GridPrefix.lean) and
[GridPrefixRank](../topology/ArborescentTopology/GridPrefixRank.lean)
compute those labels on each directed leg.
[GridWrap](../topology/ArborescentTopology/GridWrap.lean)
and [GridSocketNames](../topology/ArborescentTopology/GridSocketNames.lean)
check the wrap at the end of the circle and both labels of every visit.
[GridContinuity](../topology/ArborescentTopology/GridContinuity.lean),
[GridSocketRuns](../topology/ArborescentTopology/GridSocketRuns.lean),
[GridCourse](../topology/ArborescentTopology/GridCourse.lean) and
[GridTied](../topology/ArborescentTopology/GridTied.lean)
verify the wire equations throughout the board.

[LinePropagation](../topology/ArborescentTopology/LinePropagation.lean),
[GridPropagation](../topology/ArborescentTopology/GridPropagation.lean),
[GridComponentFlow](../topology/ArborescentTopology/GridComponentFlow.lean)
and [GridAllPorts](../topology/ArborescentTopology/GridAllPorts.lean)
prove that any solution of the wire equations is determined by the
outgoing names and one choice per unmarked circle. This covers the
unused parts of the grid as well. [GridContraction](../topology/ArborescentTopology/GridContraction.lean)
proves simultaneous contraction to the Gauss reading and the column
rule without extra hypotheses. [GridComparison](../topology/ArborescentTopology/GridComparison.lean)
reduces the continuous comparison to the local switch rule and the
two end conditions. At order one only the end conditions remain.

[WindowSites](../topology/ArborescentTopology/WindowSites.lean)
distinguishes unresolved crossings whose two legs have all endpoints
inside a given interval.
[WindowBox](../topology/ArborescentTopology/WindowBox.lean) and
[WindowHeights](../topology/ArborescentTopology/WindowHeights.lean)
bound the extra changes of height needed to exchange one of its
columns with an exterior column. Each affected leg meets the control
box, so both endpoints lie in the prescribed larger set.
[WindowColumns](../topology/ArborescentTopology/WindowColumns.lean),
[WindowTurn](../topology/ArborescentTopology/WindowTurn.lean) and
[WindowExchange](../topology/ArborescentTopology/WindowExchange.lean)
prove the exchange simultaneously for all interior resolutions,
including row exchanges by rotation. The comparison for actual
heights uses the comparison for switches in the larger set at the
same number of unresolved sites.

[WindowTrace](../topology/ArborescentTopology/WindowTrace.lean)
composes the exchanges inside a box.
[WindowSlide](../topology/ArborescentTopology/WindowSlide.lean),
[WindowNeighbor](../topology/ArborescentTopology/WindowNeighbor.lean)
and [WindowPacking](../topology/ArborescentTopology/WindowPacking.lean)
move a line just below its next larger neighbor in the interval.
[WindowGather](../topology/ArborescentTopology/WindowGather.lean)
packs the interval into consecutive rows and consecutive columns
by induction, with no changes of order inside the interval.
[WindowCarry](../topology/ArborescentTopology/WindowCarry.lean)
carries both resolutions of an additional crossing through the
packing. Its reduction uses a comparison at one more unresolved site
on a larger interval and local cancellation for the gathered arc.

[WindowLayers](../topology/ArborescentTopology/WindowLayers.lean)
proves that the nested metric balls control all intermediate legs,
including edges with a moved endpoint.
[WindowInduction](../topology/ArborescentTopology/WindowInduction.lean)
and [WindowRule](../topology/ArborescentTopology/WindowRule.lean)
apply the packing argument successively, starting with the
alternating difference bound at full order. This reduces the switch
rule at every order to cancellation for a gathered arc on a single
component.

[GaussParts](../topology/ArborescentTopology/GaussParts.lean),
[GaussGates](../topology/ArborescentTopology/GaussGates.lean) and
[GaussPatch](../topology/ArborescentTopology/GaussPatch.lean)
cut a marked circuit open at one visit and prove balance at the two
ends. [GaussJoin](../topology/ArborescentTopology/GaussJoin.lean)
and [GaussClosure](../topology/ArborescentTopology/GaussClosure.lean)
recover its signed reading by closure and determine its value at one.
[GaussExterior](../topology/ArborescentTopology/GaussExterior.lean),
[GaussRim](../topology/ArborescentTopology/GaussRim.lean) and
[GaussInsertion](../topology/ArborescentTopology/GaussInsertion.lean)
prove the insertion identity whenever both visits to every crossing
in a set form a single consecutive run. This allows unmarked
components and a circuit with no other visits.

[GaussLocal](../topology/ArborescentTopology/GaussLocal.lean),
[WindowCore](../topology/ArborescentTopology/WindowCore.lean) and
[WindowCancel](../topology/ArborescentTopology/WindowCancel.lean)
cancel the local factor when the run occurs in the pair and in the
affected component with the same last visit. This leaves the
cyclic-order condition for a gathered interval.

[GaussInterval](../topology/ArborescentTopology/GaussInterval.lean)
recognizes a run by lifting a short interval of the source circle.
[WindowOffset](../topology/ArborescentTopology/WindowOffset.lean),
[WindowLegs](../topology/ArborescentTopology/WindowLegs.lean)
and [WindowBetween](../topology/ArborescentTopology/WindowBetween.lean)
compute the signed times of visits relative to their nearest sampled
vertices. The two partial legs at the ends of the interval are
included in the order check.
[WindowConsecutive](../topology/ArborescentTopology/WindowConsecutive.lean)
proves that the gathered crossings form a run, with the same last
visit in every sublink containing that component.

[WindowTransport](../topology/ArborescentTopology/WindowTransport.lean)
proves the local switch rule and the comparison of sampled grids
at every order. For a continuous path of embeddings of two circles
in three-space, `Embedded.ratio` gives exact equality after cross
multiplication for all nonzero arguments, assuming the two endpoint
readings. There are no hypotheses on intermediate projections.
For knots, `PairedCables.polynomial` reduces the comparison to
constructing the two clasp resolutions and the paths between them
with those readings. The subsequent argument uses transport of
tubular coordinates along an ambient isotopy of the three-sphere.

[MeshBlocks](../topology/ArborescentTopology/MeshBlocks.lean),
[MeshTails](../topology/ArborescentTopology/MeshTails.lean)
and [MeshHeads](../topology/ArborescentTopology/MeshHeads.lean)
allow each sampled vertex to be replaced by a nonempty block of
successive vertices. [MeshRefine](../topology/ArborescentTopology/MeshRefine.lean)
and [MeshRefineHits](../topology/ArborescentTopology/MeshRefineHits.lean)
prove that no new crossing is introduced when different blocks remain
separated in each coordinate and short rows run towards the next block.
[MeshRefineNames](../topology/ArborescentTopology/MeshRefineNames.lean),
[MeshRefineOrder](../topology/ArborescentTopology/MeshRefineOrder.lean)
and [MeshRefineMove](../topology/ArborescentTopology/MeshRefineMove.lean)
identify the signed readings of both components and the whole pair.

[MeshTies](../topology/ArborescentTopology/MeshTies.lean)
and [MeshSpread](../topology/ArborescentTopology/MeshSpread.lean)
construct such blocks in any neighborhood of the repeated vertices.
[MeshRound](../topology/ArborescentTopology/MeshRound.lean) and
[MeshReading](../topology/ArborescentTopology/MeshReading.lean)
prove that for a continuous endpoint it suffices to realize the
prescribed reading to arbitrary accuracy on an unbounded set of
mesh sizes. The proof fills all the gaps between mesh sizes.

[MarkSpacing](../topology/ArborescentTopology/MarkSpacing.lean)
and [MarkMotion](../topology/ArborescentTopology/MarkMotion.lean)
bound changes to the cyclic order of a finite collection of marked
points. [MarkPlan](../topology/ArborescentTopology/MarkPlan.lean)
and [MarkRestrict](../topology/ArborescentTopology/MarkRestrict.lean)
encode the directions of the horizontal and vertical visits and the
upper strand. Matching these visits in the pair also recovers each
component reading. [MarkMesh](../topology/ArborescentTopology/MarkMesh.lean)
and [MarkCapture](../topology/ArborescentTopology/MarkCapture.lean)
shift a mesh away from every visit and isolate the two intervals
containing the visits to each crossing.
[MarkMatch](../topology/ArborescentTopology/MarkMatch.lean)
and [MarkReading](../topology/ArborescentTopology/MarkReading.lean)
reduce the endpoint condition to testing which pairs of intervals
produce crossings and with which signs.

[StraightDrawing](../topology/ArborescentTopology/StraightDrawing.lean)
specifies continuous drawings with a strictly monotone planar
coordinate locally along each strand and straight horizontal and
vertical segments near each marked double point.
[StraightOrder](../topology/ArborescentTopology/StraightOrder.lean),
[StraightExclude](../topology/ArborescentTopology/StraightExclude.lean)
and [StraightCapture](../topology/ArborescentTopology/StraightCapture.lean)
exclude extra crossings along one arc and locate every crossing
inside its two sampling intervals.
[StraightUniform](../topology/ArborescentTopology/StraightUniform.lean)
makes the scale uniform over pairs of source points.
[StraightSigns](../topology/ArborescentTopology/StraightSigns.lean)
and [StraightReading](../topology/ArborescentTopology/StraightReading.lean)
prove the converse and the signed endpoint reading.
[StraightTransport](../topology/ArborescentTopology/StraightTransport.lean)
proves invariance of the two-component quotient for such endpoint
drawings under arbitrary continuous embedding paths in three-space.
The planar conditions are only imposed at the endpoints. Extending
this to arbitrary topological crossing charts and constructing the
clasped parallels of the knot are additional steps.

[PoleMotion](../topology/ArborescentTopology/PoleMotion.lean)
and [PolePath](../topology/ArborescentTopology/PolePath.lean)
use multiplication by a unit quaternion to follow a moving point
at infinity.
[PoleShadow](../topology/ArborescentTopology/PoleShadow.lean),
[PoleRay](../topology/ArborescentTopology/PoleRay.lean) and
[PoleComplement](../topology/ArborescentTopology/PoleComplement.lean)
prove that any point in the complement of the initial drawing can
be joined to infinity there. A small displacement allows a vertical
ray missing the link.
[PoleAmbient](../topology/ArborescentTopology/PoleAmbient.lean)
uses the ambient isotopy to carry this path, giving a pole that
avoids the link and returns to the original point at infinity.
This proves the quotient identity in the three-sphere for the
endpoint drawings with their specified parametrizations.

[EmbeddingPath](../topology/ArborescentTopology/EmbeddingPath.lean)
uses paths in the space of injective maps to concatenate deformations.
[CircleLift](../topology/ArborescentTopology/CircleLift.lean)
and [CirclePath](../topology/ArborescentTopology/CirclePath.lean)
straighten any reparametrization of a circle to the identity or reversal,
through injective maps. [PairParameter](../topology/ArborescentTopology/PairParameter.lean)
and [PairPath](../topology/ArborescentTopology/PairPath.lean)
recover a permutation and two directions from an ambient isotopy
of the links as sets. [PairShift](../topology/ArborescentTopology/PairShift.lean)
and [PlanParameter](../topology/ArborescentTopology/PlanParameter.lean)
track the effect on the drawing.
[GaussPermutation](../topology/ArborescentTopology/GaussPermutation.lean),
[PlanPermutation](../topology/ArborescentTopology/PlanPermutation.lean)
and [PlanDirections](../topology/ArborescentTopology/PlanDirections.lean)
verify the network moves for permuting components and reversing
both orientations. In [AmbientQuotient](../topology/ArborescentTopology/AmbientQuotient.lean),
the quotient agrees for either the given orientations or the orientation
obtained by reversing one component. The choice holds simultaneously
at all nonzero arguments, with denominators cleared.

[RibbonStrip](../topology/ArborescentTopology/RibbonStrip.lean)
and [RibbonCross](../topology/ArborescentTopology/RibbonCross.lean)
compute the two contractions of a crossing of oppositely oriented
parallels. There are four ordinary crossings in this block.
[RibbonSum](../topology/ArborescentTopology/RibbonSum.lean),
[RibbonTile](../topology/ArborescentTopology/RibbonTile.lean),
[RibbonInput](../topology/ArborescentTopology/RibbonInput.lean)
and [RibbonStep](../topology/ArborescentTopology/RibbonStep.lean)
remove one passage at a time in the full coloring sum, allowing
the other passage through the same crossing to occur anywhere
else in the circuit. [RibbonCircuit](../topology/ArborescentTopology/RibbonCircuit.lean)
and [RibbonCut](../topology/ArborescentTopology/RibbonCut.lean)
propagate the cap from a cut until the circuit is exhausted.

[RibbonNames](../topology/ArborescentTopology/RibbonNames.lean)
and [RibbonNetwork](../topology/ArborescentTopology/RibbonNetwork.lean)
identify this contraction with the sum for an explicit list of signed
gates. [RibbonEnds](../topology/ArborescentTopology/RibbonEnds.lean)
and [RibbonTurn](../topology/ArborescentTopology/RibbonTurn.lean)
prove that smoothing the distinguished crossing gives the circle
value, even with arbitrary additional half twists. This includes
the crossing-free starting diagram.
[RibbonRecover](../topology/ArborescentTopology/RibbonRecover.lean)
and [RibbonProjection](../topology/ArborescentTopology/RibbonProjection.lean)
construct the band networks from any spherical knot projection
and recover the knot polynomial given compatible drawings and
deformations of both closures. Their geometric realization and
transport through arbitrary ambient isotopies remain to be proved.

[CableCurve](../topology/ArborescentTopology/CableCurve.lean),
[CablePair](../topology/ArborescentTopology/CablePair.lean) and
[CableDirection](../topology/ArborescentTopology/CableDirection.lean)
construct paths of pairs from a fixed knot and an oppositely
oriented moving companion. Reparametrizing the core induces the
same orientation change on both circles.
[CablePush](../topology/ArborescentTopology/CablePush.lean),
[CableAvoid](../topology/ArborescentTopology/CableAvoid.lean)
and [CableTransition](../topology/ArborescentTopology/CableTransition.lean)
treat a companion carried into the positive half of the target tube.
An injection of the normal plane into that half plane fixes the
compact companion. Applying it to a contraction onto the core
gives a path to a straight parallel that avoids the core throughout.

[CableFrame](../topology/ArborescentTopology/CableFrame.lean)
and [CableOverlap](../topology/ArborescentTopology/CableOverlap.lean)
recover the new tubular coordinates from an ambient isotopy.
[CableComplement](../topology/ArborescentTopology/CableComplement.lean),
[CableFree](../topology/ArborescentTopology/CableFree.lean)
and [CableCarry](../topology/ArborescentTopology/CableCarry.lean)
move the projection pole in the complement of the cable.
[CableShell](../topology/ArborescentTopology/CableShell.lean)
and [CableBearing](../topology/ArborescentTopology/CableBearing.lean)
give a sufficient condition for transport using a longitude
lying on the positive side in the new coordinates.

[PlaneOverlap](../topology/ArborescentTopology/PlaneOverlap.lean)
uses a real lift of a circle-valued function to show that two points
joined in each member of a two-set open cover of the plane are
joined in the intersection. [PlaneBridge](../topology/ArborescentTopology/PlaneBridge.lean)
and [PlanePeriod](../topology/ArborescentTopology/PlanePeriod.lean)
use this to find a horizontal period in an arbitrarily narrow strip
of a periodic perturbation of the vertical coordinate.
[CablePeriod](../topology/ArborescentTopology/CablePeriod.lean)
descends the path to a continuous longitude on the torus.
[CableRadius](../topology/ArborescentTopology/CableRadius.lean)
records the longitudinal displacement in a small change of radius.
The resulting path of circles is injective at every time, including
when the loop on the torus crosses itself.
[CableNear](../topology/ArborescentTopology/CableNear.lean)
and [CableUnit](../topology/ArborescentTopology/CableUnit.lean)
therefore prove cable transport if the angular coordinate of the
transition on a small torus is the meridional angle, up to sign and
a continuous real correction.

[AngleClass](../topology/ArborescentTopology/AngleClass.lean),
[AnglePeriods](../topology/ArborescentTopology/AnglePeriods.lean)
and [AngleUnits](../topology/ArborescentTopology/AngleUnits.lean)
split a continuous angular coordinate on a torus into its two
integral periods and a continuous real correction.
[NormalRadius](../topology/ArborescentTopology/NormalRadius.lean)
and [NormalPull](../topology/ArborescentTopology/NormalPull.lean)
compare the periods on loops of variable radius.
[NormalInverse](../topology/ArborescentTopology/NormalInverse.lean)
and [NormalUnit](../topology/ArborescentTopology/NormalUnit.lean)
pull back a small meridian by the inverse transition. Its longitudinal
degree is zero, so the two meridional degrees multiply to one.

[NormalTwist](../topology/ArborescentTopology/NormalTwist.lean)
and [CableTwist](../topology/ArborescentTopology/CableTwist.lean)
extend integral changes of angle over the core of each tube.
[CableAffine](../topology/ArborescentTopology/CableAffine.lean)
and [CableTransport](../topology/ArborescentTopology/CableTransport.lean)
prove that any ambient isotopy of the two cores in the three-sphere
matches all the framed parallels by one affine isometry of the
integers. Thus two adjacent framings match two adjacent framings,
possibly in reverse order. The proof uses open tubular charts and
has no smoothness assumption on the isotopy.

[RibbonParity](../topology/ArborescentTopology/RibbonParity.lean)
pairs each two-color assignment with its complement. At one the
weights are integral, so a nonempty network cannot have value one.
[RibbonReversed](../topology/ArborescentTopology/RibbonReversed.lean)
shows that a reversed matching of the two clasp signs would force
exactly that value, by the skein identity at the two ends.
[CableEndpoints](../topology/ArborescentTopology/CableEndpoints.lean)
and [CableProjection](../topology/ArborescentTopology/CableProjection.lean)
deduce equality of the projected polynomials for ambiently isotopic
knots from a condition on each projection separately. One end needs
drawings of the two closures at each pair of adjacent framings.
The other end needs just one pair. This yields the span lower bound
assuming the single-projection construction, called `BandProperty`.
The proof below supplies the drawings and tubular charts after a
common reflection, using `Flatten.Realizes`.

[CableNames](../topology/ArborescentTopology/CableNames.lean)
and [CableWeights](../topology/ArborescentTopology/CableWeights.lean)
evaluate a two-component drawing using any bijective naming of
the incoming edges that agrees with the cyclic successors. The
argument uses symmetry of the crossing weight to allow either
order of the two axes.
[CableSingle](../topology/ArborescentTopology/CableSingle.lean)
and [CableCircuit](../topology/ArborescentTopology/CableCircuit.lean)
convert between the positive order of the axes and the convention
of recording the overpass first.
[CableSites](../topology/ArborescentTopology/CableSites.lean)
and [CableParts](../topology/ArborescentTopology/CableParts.lean)
show that deleting one component leaves exactly one diagonal crossing
per original crossing. Given its sign and cyclic order, the remaining
diagram reads the original circuit, including when its direction
is reversed.

[CableRowSum](../topology/ArborescentTopology/CableRowSum.lean)
expands an arbitrary row of half twists into a sum over the colors
between them. [CableRoute](../topology/ArborescentTopology/CableRoute.lean)
allows the original circuit to have no crossings.
[CableVisits](../topology/ArborescentTopology/CableVisits.lean),
[CableEdges](../topology/ArborescentTopology/CableEdges.lean)
and [CableTrace](../topology/ArborescentTopology/CableTrace.lean)
name every edge using two encounters at each original visit and one
at each twist. The two sides of the cable have opposite orientations.
[CableSquare](../topology/ArborescentTopology/CableSquare.lean)
and [CableTwistWeights](../topology/ArborescentTopology/CableTwistWeights.lean)
identify the four factors per crossing and the remaining factors per twist.
[CableValue](../topology/ArborescentTopology/CableValue.lean)
then proves equality with the band closure sum.
[CableRestrict](../topology/ArborescentTopology/CableRestrict.lean)
deduces both individual component orders from the combined order.
[CableCriterion](../topology/ArborescentTopology/CableCriterion.lean)
therefore reduces the required drawings to their geometry, signs
and order. No network identity or Reidemeister sequence is needed
as an input to `TubeDrawings.bands`.

[CableCentered](../topology/ArborescentTopology/CableCentered.lean)
and [CableCenteredPath](../topology/ArborescentTopology/CableCenteredPath.lean)
move the parallels to opposite sides of the core through embedded
pairs. [TwistDegree](../topology/ArborescentTopology/TwistDegree.lean)
reads the integer framing from the change in a real lift.
[TwistHand](../topology/ArborescentTopology/TwistHand.lean)
chooses the same initial twists for two adjacent framings, with
opposite final signs. [TwistSchedule](../topology/ArborescentTopology/TwistSchedule.lean)
and [TwistInterval](../topology/ArborescentTopology/TwistInterval.lean)
confine those rotations to disjoint intervals.
[TwistMeridian](../topology/ArborescentTopology/TwistMeridian.lean),
[TwistOffset](../topology/ArborescentTopology/TwistOffset.lean),
[TwistLinear](../topology/ArborescentTopology/TwistLinear.lean)
and [TwistFibers](../topology/ArborescentTopology/TwistFibers.lean)
compute the transverse coordinates. The two lateral positions agree
exactly at the designated centers, where the depth order gives the
chosen overpass.

[CableLines](../topology/ArborescentTopology/CableLines.lean)
and [CableCharts](../topology/ArborescentTopology/CableCharts.lean)
give the full straight crossing test from local linear formulas and
strict depth order at the center.
[TwistStrip](../topology/ArborescentTopology/TwistStrip.lean)
and [TwistCharts](../topology/ArborescentTopology/TwistCharts.lean)
prove these formulas for the projected twists in a diagonal strip,
and classify the fibers there. [TwistMonotone](../topology/ArborescentTopology/TwistMonotone.lean)
and [TwistTravel](../topology/ArborescentTopology/TwistTravel.lean)
prove strict travel in a coordinate even at the joins with straight
portions of the two strands.

[TwistSupport](../topology/ArborescentTopology/TwistSupport.lean)
and [TwistRegular](../topology/ArborescentTopology/TwistRegular.lean)
extend the coordinate test to the whole parallel by proving that the
drawing is locally unchanged outside the strip.
[CableClock](../topology/ArborescentTopology/CableClock.lean)
cuts the parameter circle before the first crossing.
[CableSpacing](../topology/ArborescentTopology/CableSpacing.lean),
[CableTiming](../topology/ArborescentTopology/CableTiming.lean),
[CableTimes](../topology/ArborescentTopology/CableTimes.lean)
and [CableClockNext](../topology/ArborescentTopology/CableClockNext.lean)
prove the cyclic order for all sufficiently small radii. This includes
the return from the last twist when the core has no crossings.
[CableMarks](../topology/ArborescentTopology/CableMarks.lean)
and [CablePoints](../topology/ArborescentTopology/CablePoints.lean)
construct the signed crossing data with that order.

[BoardPatch](../topology/ArborescentTopology/BoardPatch.lean)
describes the local projection of a tubular chart near a crossing.
[BoardOverlap](../topology/ArborescentTopology/BoardOverlap.lean)
and [BoardUniform](../topology/ArborescentTopology/BoardUniform.lean)
use compactness of the product of the core with itself to exclude
every other coincidence for small normal vectors.
[BoardBranches](../topology/ArborescentTopology/BoardBranches.lean)
and [BoardCharts](../topology/ArborescentTopology/BoardCharts.lean)
verify the four straight crossings over each original crossing.
[BoardSides](../topology/ArborescentTopology/BoardSides.lean)
and [BoardFibers](../topology/ArborescentTopology/BoardFibers.lean)
identify the full list of double points.
[BoardDrawn](../topology/ArborescentTopology/BoardDrawn.lean)
constructs the drawings at every pair of adjacent framings from
a single adapted tubular chart, and [BoardProjection](../topology/ArborescentTopology/BoardProjection.lean)
proves polynomial invariance for projections admitting these
coordinates. The construction below realizes the signed cyclic visits
of an arbitrary projection on an ambiently isotopic core after one
common reflection.

[PlaneAntipodal](../topology/ArborescentTopology/PlaneAntipodal.lean)
and [PlaneEssential](../topology/ArborescentTopology/PlaneEssential.lean)
give an elementary winding proof of [invariance of domain in the plane](../topology/ArborescentTopology/PlaneOpen.lean). A continuous injection on a neighborhood sends sufficiently small circles to loops with no real argument about the image of the center.
[CollarOpen](../topology/ArborescentTopology/CollarOpen.lean)
applies this to the cylinder. [CollarNear](../topology/ArborescentTopology/CollarNear.lean)
and [CollarRadius](../topology/ArborescentTopology/CollarRadius.lean)
prove uniform injectivity of a sufficiently thin planar strip lifted by a continuous height function with embedded core.
[CollarFrame](../topology/ArborescentTopology/CollarFrame.lean)
and [CollarAgreement](../topology/ArborescentTopology/CollarAgreement.lean)
give the open tubular embedding with the prescribed coordinates near the core. [CollarBoard](../topology/ArborescentTopology/CollarBoard.lean)
deduces standard tubular coordinates from a locally injective planar strip with the specified crossing and travel conditions.

[SlopeSets](../topology/ArborescentTopology/SlopeSets.lean)
and [SlopeWeights](../topology/ArborescentTopology/SlopeWeights.lean)
use Mathlib's metric on the additive circle to construct a Lipschitz field. The local requirement is a positive lower bound for the speed of some signed coordinate, permitting corners.
[SlopeStrip](../topology/ArborescentTopology/SlopeStrip.lean)
and [SlopeLocal](../topology/ArborescentTopology/SlopeLocal.lean)
separate nearby transverse fibers by a strict scalar product.
[SlopeRails](../topology/ArborescentTopology/SlopeRails.lean)
proves strict coordinate travel on both displaced strands.
[SlopeCrossings](../topology/ArborescentTopology/SlopeCrossings.lean)
and [SlopeInterval](../topology/ArborescentTopology/SlopeInterval.lean)
recover exact charts at horizontal and vertical visits and along an unused diagonal segment.
[SlopeBoard](../topology/ArborescentTopology/SlopeBoard.lean)
constructs the open tube from a single such curve.
[RegularForm.polynomial](../topology/ArborescentTopology/SlopeProjection.lean)
therefore compares any two ambiently isotopic projections admitting these regular parametrizations with the recorded signs and cyclic visits.

[FlattenMissing](../topology/ArborescentTopology/FlattenMissing.lean)
and [FlattenPole](../topology/ArborescentTopology/FlattenPole.lean)
locate a free point in the rear face for every spherical knot projection, using only finiteness of the double points.
[FlattenTilt](../topology/ArborescentTopology/FlattenTilt.lean)
uses one fixed reflection for the comparison of both knots and moves the free point to the stereographic pole.
[FlattenShear](../topology/ArborescentTopology/FlattenShear.lean)
and [FlattenFormula](../topology/ArborescentTopology/FlattenFormula.lean)
straighten the projection fibers over the compact knot by an ambient isotopy. The resulting [planar picture](../topology/ArborescentTopology/FlattenImage.lean)
has [exactly the same double points and height order](../topology/ArborescentTopology/FlattenDecode.lean).
[FlattenMarks](../topology/ArborescentTopology/FlattenMarks.lean)
retains the two labelled visits at each crossing.
[FlattenComparison](../topology/ArborescentTopology/FlattenComparison.lean)
proves polynomial equality if both marked pictures can be redrawn in the regular form. Only the common reflection is used in transporting the ambient isotopy between knots. It is never assumed isotopic to the identity.

[ExitChord](../topology/ArborescentTopology/ExitChord.lean)
expresses the angular separation between two nonzero points in terms of the two bearings of their chord.
[ExitLog](../topology/ArborescentTopology/ExitLog.lean)
and [ExitTurns](../topology/ArborescentTopology/ExitTurns.lean)
show that a continuous real correction of chord angles is symmetric and determines a single rotation for each radially visible point.
[ExitSweep](../topology/ArborescentTopology/ExitSweep.lean)
interpolates these rotations without collisions.
[ExitInverse](../topology/ArborescentTopology/ExitInverse.lean)
and [ExitRead](../topology/ArborescentTopology/ExitRead.lean)
check the orientation change on the rear stereographic face by factoring the inverted chord.
[ExitLocal](../topology/ArborescentTopology/ExitLocal.lean)
and [FlattenCharted](../topology/ArborescentTopology/FlattenCharted.lean)
prove that every spherical projection has positive local coordinates in the plane after indexing its visits by the recorded crossing signs.
[FlattenReduction](../topology/ArborescentTopology/FlattenReduction.lean)
deduces equality and the crossing lower bound from planar regularization.

[ExitLast](../topology/ArborescentTopology/ExitLast.lean)
and [ExitVisible](../topology/ArborescentTopology/ExitVisible.lean)
show that the last exits from a small diamond are outermost along the corresponding rays in a crossing chart, even when an arm leaves and reenters the diamond.
[ExitRadials](../topology/ArborescentTopology/ExitRadials.lean)
moves these directions simultaneously.
[ExitSpokes](../topology/ArborescentTopology/ExitSpokes.lean)
and [ExitStar](../topology/ArborescentTopology/ExitStar.lean)
construct mutually disjoint replacement arms with prescribed initial speeds and the same endpoints.
[ExitJunction](../topology/ArborescentTopology/ExitJunction.lean)
gives the four directed coordinate arms at a crossing.
[ExitSite](../topology/ArborescentTopology/ExitSite.lean)
gives two opposite diagonal arms at an ordinary point.

[BendInfinity](../topology/ArborescentTopology/BendInfinity.lean)
extends ambient isotopies of three-space across the point at infinity.
[BendHeight](../topology/ArborescentTopology/BendHeight.lean)
matches arbitrary continuous heights above the same marked plane curve with the same overpass choices.
[BendTurn](../topology/ArborescentTopology/BendTurn.lean)
and [BendPoint](../topology/ArborescentTopology/BendPoint.lean)
give planar homeomorphisms carrying one vanishing displacement vector to another, allowing unbounded winding at their common endpoint.
[BendPeak](../topology/ArborescentTopology/BendPeak.lean)
and [BendCaps](../topology/ArborescentTopology/BendCaps.lean)
use these maps to isotope upper and lower caps with two branches per horizontal slice. This step assumes that the arcs have already been given the specified heights and that the portions in the middle slab agree.

[BendWindow](../topology/ArborescentTopology/BendWindow.lean)
and [BendOutside](../topology/ArborescentTopology/BendOutside.lean)
isolate the visits to a given point and separate a small diamond from the complementary arcs.
[BendGlue](../topology/ArborescentTopology/BendGlue.lean)
and [BendRaise](../topology/ArborescentTopology/BendRaise.lean)
construct continuous cap heights with the required order.
[BendReplace](../topology/ArborescentTopology/BendReplace.lean)
proves that any replacement preserving the marked diagram and agreeing off the selected intervals is ambiently isotopic to the original.
[BendFibers](../topology/ArborescentTopology/BendFibers.lean)
checks the double points after inserting the star.
[BendAll](../topology/ArborescentTopology/BendAll.lean)
proves `Bend.based`, giving simultaneous straight coordinate germs at every crossing and a free diagonal germ while preserving the ambient knot.

[TrailRoute](../topology/ArborescentTopology/TrailRoute.lean)
describes simple arcs with one-sided diagonal linear germs.
[TrailTrim](../topology/ArborescentTopology/TrailTrim.lean)
removes loops at the last intersection along a new segment.
[TrailOpen](../topology/ArborescentTopology/TrailOpen.lean)
and [TrailGate](../topology/ArborescentTopology/TrailGate.lean)
connect two boundary points through an open region with specified approach half-planes and a connected interior path.
[TrailCorner](../topology/ArborescentTopology/TrailCorner.lean)
excludes immediate reversals by injectivity.
[TrailBridge](../topology/ArborescentTopology/TrailBridge.lean)
gives a connecting arc on any prescribed nondegenerate interval, with a strictly monotone coordinate at each corner and compatible directions at the ends.

[TrailFence](../topology/ArborescentTopology/TrailFence.lean)
separates the interior of a crossing-free subarc from the rest of the projection, with one-sided access to the endpoints.
[TrailBypass](../topology/ArborescentTopology/TrailBypass.lean)
and [TrailIsotope](../topology/ArborescentTopology/TrailIsotope.lean)
insert a simple replacement within that region by ambient isotopy.
[TrailJoins](../topology/ArborescentTopology/TrailJoins.lean)
and [TrailSpeed](../topology/ArborescentTopology/TrailSpeed.lean)
derive uniform local speed bounds at each point, including both joins, on one such interval.

[TrailGap](../topology/ArborescentTopology/TrailGap.lean)
and [TrailCircuit](../topology/ArborescentTopology/TrailCircuit.lean)
apply the interval replacement finitely many times, preserving earlier speed bounds, the crossing germs and a free base arc.
[TrailLevel](../topology/ArborescentTopology/TrailLevel.lean)
gives the crossing visits and base arc locally constant heights.
[TrailCut](../topology/ArborescentTopology/TrailCut.lean)
sets the circle origin just after the base arc while preserving all successors.
[TrailRegular](../topology/ArborescentTopology/TrailRegular.lean)
proves `Trail.regularization` for all charted planar pictures.
[AmbientJones](../topology/ArborescentTopology/AmbientJones.lean)
combines the planar, spherical and cable arguments to prove invariance for every coefficient of a projected circle under ambient isotopy.
[ConwayJones](../topology/ArborescentTopology/ConwayJones.lean)
applies this to all connected Conway presentations and to the crossing minima in Section 8.

**Free product decompositions of example covers.**
[FixedSeam](../topology/ArborescentTopology/FixedSeam.lean) proves
that in a free product a rank-two peripheral subgroup determines
a unique conjugate factor. [SeamGroups](../topology/ArborescentTopology/SeamGroups.lean)
and [TidyGroups](../topology/ArborescentTopology/TidyGroups.lean)
propagate this constraint across annuli and then the closing torus
of any reduced internal edge. Thus every injection of its cover group
into a binary free product lands in one conjugate factor.
[SeriesGroups](../topology/ArborescentTopology/SeriesGroups.lean)
applies this to every standard cover in Section 8. Its fundamental
group has no nontrivial free product decomposition. In particular
every collared vertical cut whose two capped links have Conway
presentations has an unknotted side, even if the cut is invisible in
the original presentation. This is the precise scope of
[PresentedPrime](../topology/ArborescentTopology/FixedCuts.lean).

**Arbitrary separating spheres.**
[SpherePeriods](../topology/ArborescentTopology/SpherePeriods.lean)
proves simple connectivity of the two-sphere by gluing two closed
disks. Consequently the collar comparison needs agreement only near
the cutting sphere. [CommonSphere](../topology/ArborescentTopology/CommonSphere.lean)
and [SplitPieces](../topology/ArborescentTopology/SplitPieces.lean)
construct standard covers of both capped pieces of an arbitrary
collared vertical cut in a presented link, without requiring Conway
presentations of the pieces. [CutProduct](../topology/ArborescentTopology/CutProduct.lean)
proves the free product formula for **any** choices of standard
covers and basepoints. For each example knot, one of the capped
links has a simply connected standard cover.

Upstairs, [SphereProduct](../topology/ArborescentTopology/SphereProduct.lean)
proves the free product formula for a simply connected seam.
[CutExtension](../topology/ArborescentTopology/CutExtension.lean)
derives local extension and connectedness of both sides from the
whole space and seam. [SeparatedSphere](../topology/ArborescentTopology/SeparatedSphere.lean)
proves that in each example cover, any two closed subsets covering
the space and intersecting in an embedded two-sphere include a
simply connected side. No collar or triangulation is assumed here.
The collar and ball criteria below apply to bicollared spheres.
The ball argument below strengthens this conclusion for spheres lifted
from knot decompositions.

**Shrinkage for collared spheres.** [LiftCollapse](../topology/ArborescentTopology/LiftCollapse.lean)
and [TwoFibres](../topology/ArborescentTopology/TwoFibres.lean) prove the
two lifting steps of [Brown's argument, Theorems 3 and 4](https://www.maths.gla.ac.uk/~mpowell/Brown%20Schoenflies.pdf).
The first lift leaves just one exceptional fibre. The second lift gives
an open embedding fixing that fibre with image in any prescribed neighborhood.
[EuclideanZoom](../topology/ArborescentTopology/EuclideanZoom.lean)
constructs the open embeddings used for compression.
[PoleThree](../topology/ArborescentTopology/PoleThree.lean)
and [FlatThree](../topology/ArborescentTopology/FlatThree.lean)
supply stereographic charts about arbitrary poles.
[RoundCell](../topology/ArborescentTopology/RoundCell.lean) proves that each
exceptional fibre of a two-point collapse of the round three-sphere
has a neighborhood basis of open three-cells.

[InsideCell](../topology/ArborescentTopology/InsideCell.lean) and
[InsideMove](../topology/ArborescentTopology/InsideMove.lean) shrink
a compact subset inside such a chart, keeping a given point fixed.
[CellularBall](../topology/ArborescentTopology/CellularBall.lean)
applies the shrinking limit to a map to the ball with just one exceptional
fibre. [BallCollapse](../topology/ArborescentTopology/BallCollapse.lean)
collapses the boundary of the ball to a pole.
[OneSidedBall](../topology/ArborescentTopology/OneSidedBall.lean) and
[CollaredSide](../topology/ArborescentTopology/CollaredSide.lean)
conclude that a compact space with a single parametrized sphere boundary
and an inner collar is a three-ball if it embeds in the three-sphere
with open interior. The homeomorphism extends the boundary parametrization.

[WallPeriod](../topology/ArborescentTopology/WallPeriod.lean)
constructs the integer jump across an embedded sphere with a product
neighborhood. [WallSides](../topology/ArborescentTopology/WallSides.lean)
and [SplitSphere](../topology/ArborescentTopology/SplitSphere.lean) prove
that vanishing first periods force two closed sides with inner collars.
[EnclosedSide](../topology/ArborescentTopology/EnclosedSide.lean)
gives a simply connected such side for each bicollared sphere in
every example cover. It bounds a ball if the side lies in a single
open three-cell, or if it embeds in the three-sphere with open interior.
The disk construction below supplies the embedding for the examples.
[Schoenflies](../topology/ArborescentTopology/Schoenflies.lean) proves
the full bicollared sphere theorem in the round three-sphere, carrying
the equatorial sphere to the given one by an ambient homeomorphism
with the prescribed boundary parametrization.

[SubgroupLabel](../topology/ArborescentTopology/SubgroupLabel.lean)
and [RestrictPeriods](../topology/ArborescentTopology/RestrictPeriods.lean)
show that all additive periods on a fundamental-group injective subspace
become exact when restricted to a simply connected side. They compare
transport along short paths in the two subspaces. No local connectivity
is needed for their intersection. [SeamLog](../topology/ArborescentTopology/SeamLog.lean)
gives real lifts of both torus coordinates.
[SideLift](../topology/ArborescentTopology/SideLift.lean) and
[SeriesSide](../topology/ArborescentTopology/SeriesSide.lean)
apply this to the actual splice torus of each example. Its intersection
with the simply connected side lifts to a compact subset of the plane
on which the quotient to the torus is injective.

[LocalRegluing](../topology/ArborescentTopology/LocalRegluing.lean)
allows the gluing to change away from a closed side of the sphere.
[DiskContact](../topology/ArborescentTopology/DiskContact.lean)
and [JoinContact](../topology/ArborescentTopology/JoinContact.lean)
prove that a sphere bounds a ball when the two pieces embed in balls
meeting the equator along a common parametrized disk and all of the
selected side's contacts with the gluing torus lie inside that disk.

[ChartOutside](../topology/ArborescentTopology/ChartOutside.lean)
identifies the complement of an open chart ball in the round sphere
with a closed ball, with the given boundary coordinates.
[FlattenFace](../topology/ArborescentTopology/FlattenFace.lean)
and [ExteriorFace](../topology/ArborescentTopology/ExteriorFace.lean)
flatten one hemisphere to a disk.
[WallCoordinates](../topology/ArborescentTopology/WallCoordinates.lean)
and [WallChart](../topology/ArborescentTopology/WallChart.lean)
use both collars to construct the required ball embedding of a knot exterior
over any planar chart on the gluing torus.
[SeriesDisk](../topology/ArborescentTopology/SeriesDisk.lean)
reduces irreducibility of all the example covers to the enclosure of
each injectively lifted compact set in a single torus disk.

[PlaneLifts](../topology/ArborescentTopology/PlaneLifts.lean)
obtains continuous real lifts of every circle-valued map on a compact
plane set with connected complement.
[AngleCuts](../topology/ArborescentTopology/AngleCuts.lean)
uses these lifts to show that in a finite cover by closed connected
sets without triple intersections, every overlap separates the
intersection graph. [RectangleLeaf](../topology/ArborescentTopology/RectangleLeaf.lean)
finds a leaf. [CollapseInterval](../topology/ArborescentTopology/CollapseInterval.lean),
[MoveCoordinate](../topology/ArborescentTopology/MoveCoordinate.lean)
and [ShrinkRectangle](../topology/ArborescentTopology/ShrinkRectangle.lean)
construct homeomorphisms supported in prescribed neighborhoods of a rectangle.
[ShrinkTree](../topology/ArborescentTopology/ShrinkTree.lean)
uses them to move a tree of closed rectangles into any dense open set.

[PlaneTiles](../topology/ArborescentTopology/PlaneTiles.lean)
and [TiledNeighborhood](../topology/ArborescentTopology/TiledNeighborhood.lean)
enclose any compact plane set in a tiled neighborhood inside a prescribed open set.
[VerticalRuns](../topology/ArborescentTopology/VerticalRuns.lean)
covers the tiles with maximal vertical rectangles and proves that no three meet.
[FillPlane](../topology/ArborescentTopology/FillPlane.lean)
fills each connected component's bounded complementary regions.
The result is still tiled and can be compressed by a homeomorphism
supported in any prescribed neighborhood.
[ProjectFill](../topology/ArborescentTopology/ProjectFill.lean)
shows that filling a connected component preserves injectivity of projection
to the torus. Two translates meeting after filling would have to be nested,
which boundedness excludes for a nonzero translation.

[ProjectMotion](../topology/ArborescentTopology/ProjectMotion.lean)
projects the compressions to the torus.
[TorusEnclosure](../topology/ArborescentTopology/TorusEnclosure.lean)
treats the finitely many components in turn, keeping the part outside
each filled set fixed. [DiskEnclosure](../topology/ArborescentTopology/DiskEnclosure.lean)
uses a dense planar chart in the torus to put the entire compact set
in one open disk.
[SeriesIrreducible](../topology/ArborescentTopology/SeriesIrreducible.lean)
now proves `Brown.family_irreducible` for every compact Hausdorff
standard double branched cover of every example with \(0\le p\le n\)
and \(n\ge1\). For any bicollared two-sphere, `family_ball` supplies
an embedding of the closed round ball with open interior and the
prescribed boundary parametrization. The argument requires no
transversality between the sphere and the torus.

**Detecting a nontrivial vertical decomposition.**
[TriangleGenerators](../topology/ArborescentTopology/TriangleGenerators.lean)
constructs three generators of the actual cover group for a reduced
triple. [TriangleFactor](../topology/ArborescentTopology/TriangleFactor.lean)
shows that their relations at unit determinant force the image in any
free product into a conjugate factor. [PrimeTrace](../topology/ArborescentTopology/PrimeTrace.lean)
now treats every reduction. [PrimeCriterion](../topology/ArborescentTopology/PrimeCriterion.lean)
proves that zero nonempty components means exactly the unknot, one
means exactly a nontrivial knot without a nontrivial presented vertical
decomposition, and several means such a decomposition exists. For
determinant-one Conway knots the middle condition is equivalent to a
nontrivial freely indecomposable fundamental group of the standard
cover. The criterion does not assume primeness or unique factorization.

**Uniqueness of the component groups.**
[FactorFamily](../topology/ArborescentTopology/FactorFamily.lean)
and [CombineFactors](../topology/ArborescentTopology/CombineFactors.lean)
prove uniqueness up to permutation and group isomorphism by matching
injections up to conjugacy. [TraceFactors](../topology/ArborescentTopology/TraceFactors.lean)
gives the family for each trace on the actual fundamental group.
[TraceCounts](../topology/ArborescentTopology/TraceCounts.lean)
and [SingleFive](../topology/ArborescentTopology/SingleFive.lean)
show that the number of nonempty components and the number of finite
ones depend only on the group. The finite ones are precisely the
spherical triples and have group \(\mathrm{SL}(2,5)\).
[SignedOccurrence](../topology/ArborescentTopology/SignedOccurrence.lean)
proves that a signed pretzel occurs in an iterated collared cut if
and only if this second count is positive. Allowing nonpresented
intermediate tangles gives the same occurrence test. This matches
component groups up to isomorphism and does not assert uniqueness
of the knot types from their groups.

**Removing every signed factor.** [KnotCounts](../topology/ArborescentTopology/KnotCounts.lean)
and [CutCounts](../topology/ArborescentTopology/CutCounts.lean) prove
that both counts add across presented cuts. Replacing a signed pretzel
by an unknot subtracts one from each count. [AllSigned](../topology/ArborescentTopology/AllSigned.lean)
selects all spherical triples by their denominators. In
[FullStability](../topology/ArborescentTopology/FullStability.lean),
`complete_stability` constructs a determinant-one remainder with both
deficit bounds and the exact residual component count. No iterated
collared cut exposes a signed pretzel in the remainder. For every
presentation of that remainder, \(28c(J)\le 5\kappa(J)\).
The maximum also holds for arbitrary collared ball charts as detailed below.

[TorusOccurrences](../topology/ArborescentTopology/TorusOccurrences.lean)
gives the stability statement directly for copies of \(T(3,5)\) of
either handedness. Its summing trees use collared balls. Theorem
`torus_stability` gives the two deficit bounds, proves that no further
torus summand occurs in the remainder and proves maximality among
all such removals. `KnotCounts.torus_interval` realizes every intermediate
count. In the absence of these torus summands, `no_torus_bound`
gives \(28c\le 5\kappa\).

**Connected sums in arbitrary ball charts.**
[DiameterSurface](../topology/ArborescentTopology/DiameterSurface.lean)
puts the double cover of the diameter pair in the product model.
[SphereBridge](../topology/ArborescentTopology/SphereBridge.lean)
matches this model on a neighborhood of a two-point cutting sphere.
[SphereExchange](../topology/ArborescentTopology/SphereExchange.lean)
exchanges halves of covers and [SphereAxes](../topology/ArborescentTopology/SphereAxes.lean)
proves that the involution still has the standard local form.
[SphereRestore](../topology/ArborescentTopology/SphereRestore.lean)
caps each side with a ball. [LiftedSum](../topology/ArborescentTopology/LiftedSum.lean)
proves that a connected sum with radial collars in ball charts lifts to
a sphere sum of the standard covers. It constructs both summand covers
from the parent cover and proves the free product formula for arbitrary
choices of standard covers. [StandardManifold](../topology/ArborescentTopology/StandardManifold.lean)
derives the local extension property from Mathlib charts for every
Hausdorff standard cover. When compact with nonempty branch set, it is
a closed connected three-manifold. [RejoinBalls](../topology/ArborescentTopology/RejoinBalls.lean)
constructs a standard cover from the two summand covers, so existence
passes in both directions.
[SphereSumGroup](../topology/ArborescentTopology/SphereSumGroup.lean)
also gives the group formula directly from a sphere sum of spaces
without reference to knots.

[BallCriterion](../topology/ArborescentTopology/BallCriterion.lean)
proves that on a presented knot, being an \(n\)-fold sum of signed
pretzels in arbitrary collared ball charts is equivalent to the
vertical-cut criterion, with the same \(n\).
[BallPrime](../topology/ArborescentTopology/BallPrime.lean)
proves that in each such split of an example knot, one summand has a
simply connected standard cover. If both summands have presentations,
one is unknotted.

[BallRim](../topology/ArborescentTopology/BallRim.lean) and
[LiftedCollar](../topology/ArborescentTopology/LiftedCollar.lean)
construct collars for both sides of any such lifted cut.
The proof of irreducibility identifies the simply connected side
itself with a closed ball, preserving the boundary map.
[RoundCovers](../topology/ArborescentTopology/RoundCovers.lean)
proves that capping this side gives a round three-sphere.
[SeriesSummand](../topology/ArborescentTopology/SeriesSummand.lean)
then proves `Brown.family_round_summand`. In any decomposition
of an example knot in collared ball charts, one summand has a standard
double cover with total space the round three-sphere. Neither summand
needs a Conway presentation. The direct proof below proves primeness
without the general Smith theorem cited in Section 8.

[PairedZoom](../topology/ArborescentTopology/PairedZoom.lean) and
[PairedCell](../topology/ArborescentTopology/PairedCell.lean)
keep track of a great circle in the two lifts of Brown's construction.
[PairedArc](../topology/ArborescentTopology/PairedArc.lean) and
[PairedUnknot](../topology/ArborescentTopology/PairedUnknot.lean)
prove a relative version for a ball embedded in the round unknot pair.
If the tangle agrees with the two radial ends near the boundary and
matches the unknot in the interior, it is isotopic to the straight arc
relative to the boundary. In particular both arcs in any collared cut
of the unknot straighten, and both restored summands are homeomorphic
as pairs to the round unknot. Applying this criterion to the examples
requires finding the embedding of a summand ball downstairs.

[PillowMarks](../topology/ArborescentTopology/PillowMarks.lean)
uses real lifts of both torus coordinates to show that a connected
compact set whose whole preimage fits in a planar chart contains at
most one branch value. [PillowBarrier](../topology/ArborescentTopology/PillowBarrier.lean)
projects the connected complement of a chart to the pillowcase.
[OuterTiles](../topology/ArborescentTopology/OuterTiles.lean) and
[PillowDisks](../topology/ArborescentTopology/PillowDisks.lean)
fill the outermost tiled components away from this connected set and
shrink each into an open square. They produce finitely many disjoint
disk charts covering the given set, each with at most one mark at
its center. [SeriesDisks](../topology/ArborescentTopology/SeriesDisks.lean)
applies this to the intersection of one summand ball with the Conway
sphere in every collared decomposition of the Section 8 examples.
It imposes no transversality condition on the two spheres.

[PairedExterior](../topology/ArborescentTopology/PairedExterior.lean)
straightens the complement of a chart ball meeting the round unknot in
a diameter. [PairedSwap](../topology/ArborescentTopology/PairedSwap.lean)
then exchanges this ball and its exterior by a homeomorphism fixing the
boundary and respecting both unknot pairs. [AcrossDisks](../topology/ArborescentTopology/AcrossDisks.lean)
places these exchanges along the disjoint disks. At unmarked disks
the neighboring ball goes into a region missing the unknot.
[TangleCaps](../topology/ArborescentTopology/TangleCaps.lean)
provides the two unknot caps and their compatible collars for every
example directly from the computed zero-curvature fillings.

[ClosedLabels](../topology/ArborescentTopology/ClosedLabels.lean) and
[DiskLabels](../topology/ArborescentTopology/DiskLabels.lean) use path
transport on the summand ball to choose consistent homeomorphisms
on its two closed patches. [DiskChain](../topology/ArborescentTopology/DiskChain.lean)
controls overlaps by cancelling consecutive inverse exchanges.
[DiskDevelopment](../topology/ArborescentTopology/DiskDevelopment.lean)
and [DiskOpen](../topology/ArborescentTopology/DiskOpen.lean) assemble
an embedding of the whole ball with open interior.
[DiskMarks](../topology/ArborescentTopology/DiskMarks.lean) proves that
the connected arc in this ball maps into a single capped unknot and
is its entire preimage. [SeriesPrime](../topology/ArborescentTopology/SeriesPrime.lean)
applies relative straightening to this embedding. For every \(0\le p\le n\)
with \(n>0\), `Brown.family_straight` gives a boundary-fixing isotopy
of one arc to the diameter. `family_unknot_half` gives an ambient
unknot isotopy after restoring the standard cap. `family_prime_pair`
allows arbitrary reparametrizations of both restored summands in
`BallSum` and concludes that one is homeomorphic as a pair to the
round unknot.

[BallOccurrence](../topology/ArborescentTopology/BallOccurrence.lean)
rules out any further summand with standard cover group
\(\mathrm{SL}(2,5)\) after the complete removal, including iterated
cuts with no presentation of the intermediate knots.

**Sphere decomposition at the lower equality.**
[SphereFactors](../topology/ArborescentTopology/SphereFactors.lean)
defines sphere sums of \(n\) copies of the trefoil surgery, with the
round three-sphere as the empty case. The definition uses embeddings
and gluing of balls, independently of any branch presentation.
[SphereCriterionSum](../topology/ArborescentTopology/SphereCriterionSum.lean)
proves that a standard cover of a presented knot has this decomposition
if and only if the knot is a sum of \(n\) signed pretzels in collared
ball charts. This gives another characterization of lower equality for
the calculated tensor. Multiplicity is unique even without a diagram.
[SphereRecognition](../topology/ArborescentTopology/SphereRecognition.lean)
recognizes these sums on closed three-manifolds with a cut system by the
fundamental group alone and proves that every marking has exactly the
tensor level \(n\) on such sums.

**Maximal removal without intermediate diagrams.**
[SplitFamily](../topology/ArborescentTopology/SplitFamily.lean)
and [GroupCounts](../topology/ArborescentTopology/GroupCounts.lean)
recover finite factor families on both sides of any binary free product
and prove additivity of the two counts.
[CoverCounts](../topology/ArborescentTopology/CoverCounts.lean)
defines these counts on knots via their standard covers.
[BallCounts](../topology/ArborescentTopology/BallCounts.lean)
proves that removing \(i\) signed factors subtracts \(i\) from both
counts. For every unit presentation the diagram calculation gives the
greatest possible \(i\) over all matching trees of collared ball sums.
No diagram is needed on any intermediate knot or on the remainder.
At this maximum the remainder has no further summand with standard
cover group \(\mathrm{SL}(2,5)\).

[PartialRemoval](../topology/ArborescentTopology/PartialRemoval.lean)
constructs a presented remainder at every smaller nonnegative count.
[SphereRemoval](../topology/ArborescentTopology/SphereRemoval.lean)
matches trees of arbitrary sphere sums of closed three-manifolds, replacing
selected surgeries by spheres and keeping the other pieces up to
homeomorphism. [Regroup](../topology/ArborescentTopology/Regroup.lean)
and [FiveComplement](../topology/ArborescentTopology/FiveComplement.lean)
split all the selected groups off together in a single free product.
[RemovalInterval](../topology/ArborescentTopology/RemovalInterval.lean)
proves that the attainable counts agree for ball cuts of the knot,
sphere cuts of the cover, and free products of its fundamental group.
[CutRemoval](../topology/ArborescentTopology/CutRemoval.lean)
proves the sphere and group equivalence directly for closed three-manifolds
with a cut system and trivial abelianized fundamental group. It supplies
a maximal removal with a remainder built from a tree of products.

**Transport between two height graphs.** [BridgeLayer](../topology/ArborescentTopology/BridgeLayer.lean)
describes vertical intervals with disjoint interiors. The intervals can
collapse where the overpasses and underpasses join. For a connected
branch set carried by the two faces, [LayerTravel](../topology/ArborescentTopology/LayerTravel.lean)
lifts the intervals from the middle surface in the branched double.
[LayerSupport](../topology/ArborescentTopology/LayerSupport.lean) pulls
the middle double back to the knot so that a crossing retains both strands.
[SectionDescent](../topology/ArborescentTopology/SectionDescent.lean)
uses connectedness of this pullback to prove agreement at the lower face.
[`Layer.extend`](../topology/ArborescentTopology/SectionLayer.lean)
extends any section of a covering of the double from the upper face to
the entire region. This step assumes the two graphs have been supplied.

[OutsideBalls](../topology/ArborescentTopology/OutsideBalls.lean)
adds two ball embeddings along the outer faces. [SectionDouble](../topology/ArborescentTopology/SectionDouble.lean)
proves that any covering section over the upper cap in the double extends
over the whole double. [AssociatedCover](../topology/ArborescentTopology/AssociatedCover.lean)
and [AssociatedTransport](../topology/ArborescentTopology/AssociatedTransport.lean)
construct coverings for arbitrary discrete group actions and compute
transport on their fibres. Applying this to left cosets proves
[`Upper.generators`](../topology/ArborescentTopology/UpperGenerators.lean).
A cover of the branch locus in the upper cap by \(n+1\) connected sets
gives \(n\) generators of the fundamental group of any standard branched
double. [FewBridges](../topology/ArborescentTopology/FewBridges.lean)
gives simple connectivity for one upper piece and cyclicity for two.

[HeightCoordinates](../topology/ArborescentTopology/HeightCoordinates.lean)
recovers the missing coordinate on the sphere away from the poles.
[GraphHeight](../topology/ArborescentTopology/GraphHeight.lean),
[HeightPair](../topology/ArborescentTopology/HeightPair.lean) and
[HeightCaps](../topology/ArborescentTopology/HeightCaps.lean)
construct the region and both balls by interpolation and homogeneous
shears. For a projection split into two compact portions, each projecting
injectively and ordered at the double points, [ExtendHeights](../topology/ArborescentTopology/ExtendHeights.lean)
uses bounded Tietze extension and distance to the upper projection to
separate the two faces. [`Passes.Pieces.generators`](../topology/ArborescentTopology/Passes.lean)
now takes only the projection, its division into passes and the branched
double as input.

[CrossingOrder](../topology/ArborescentTopology/CrossingOrder.lean)
orders the two points in each double fibre by altitude.
[Overpasses](../topology/ArborescentTopology/Overpasses.lean)
chooses connected, closed neighborhoods in the knot of the upper
points that avoid every lower point. Their union and the complement
of its relative interior supply the two portions for any projected
circle with a positive crossing count. [ProjectionGenerators](../topology/ArborescentTopology/ProjectionGenerators.lean)
deduces a general rank bound and an upper bound on the number of
representations into any finite group.

**Agreement at undercrossings.**
[Roof](../topology/ArborescentTopology/Roof.lean) transports independently
chosen sections on the two upper sheets of the double.
[Visit](../topology/ArborescentTopology/Visit.lean) records all their
continuations to the branch locus. The set where all continuations
agree is open by
[FibreAgreement](../topology/ArborescentTopology/FibreAgreement.lean).
At a point in its closure, [VisitPairs](../topology/ArborescentTopology/VisitPairs.lean)
finds an agreeing pair from opposite upper sheets and an agreeing pair
from opposite middle lifts.
[Propagation](../topology/ArborescentTopology/Propagation.lean) deduces
that agreement can stop only below a distinct point of disagreement.
Consequently [Forcing](../topology/ArborescentTopology/Forcing.lean)
gives \(m-1\) generators for the group of the double from any \(m>0\)
upper crossing points that force agreement everywhere by this rule.

[OverOrder](../topology/ArborescentTopology/OverOrder.lean) orders the
overcrossings by traversing the actual embedded circle once.
[OverGaps](../topology/ArborescentTopology/OverGaps.lean) shows that each
gap whose endpoints disagree about membership in the open set contains
an undercrossing with a missing overcrossing.
[AlternatingSeeds](../topology/ArborescentTopology/AlternatingSeeds.lean)
selects every second overcrossing starting at position zero. Each missing
overcrossing would give two gaps of this type, all distinct. Their
undercrossings would require twice as many missing overcrossings as
exist. Thus [HalfGenerators](../topology/ArborescentTopology/HalfGenerators.lean)
bounds the rank by \(\lfloor(c-1)/2\rfloor\) for every \(c>0\).

**Regions of a projection.** [ProjectionFaces](../topology/ArborescentTopology/ProjectionFaces.lean)
bounds the number of connected components of the complement of the
actual projected curve by \(c+2\). The curve may have arbitrary embedded
arcs between crossings. [PlaneChart](../topology/ArborescentTopology/PlaneChart.lean)
and [PointDegree](../topology/ArborescentTopology/PointDegree.lean)
construct an angular coordinate with any chosen pole and point at infinity.
[SphereLog](../topology/ArborescentTopology/SphereLog.lean) and
[RegionDegrees](../topology/ArborescentTopology/RegionDegrees.lean)
show that different complementary regions give independent winding
classes on the curve, with one region reserved for infinity.
[TiedInterval](../topology/ArborescentTopology/TiedInterval.lean)
and [CircleTies](../topology/ArborescentTopology/CircleTies.lean)
measure these classes by integral differences on the \(c\) crossing
pairs and one more difference at the endpoints of the circuit.

The converse is proved in [EulerFaces](../topology/ArborescentTopology/EulerFaces.lean).
The number of complementary regions is **exactly** \(c+2\).
[FreeCircle](../topology/ArborescentTopology/FreeCircle.lean) cuts the
parametrization away from the crossings.
[FreeTies](../topology/ArborescentTopology/FreeTies.lean) prescribes
the \(c+1\) integral differences independently by Tietze extension.
[FinitePoles](../topology/ArborescentTopology/FinitePoles.lean) extends
arbitrary angular data on a compact plane set outside a finite set of
points. [RemovePole](../topology/ArborescentTopology/RemovePole.lean)
subtracts the winding at each of these points and fills the disk left
behind. Thus the region vectors generate all the differences.
[FaceIndex](../topology/ArborescentTopology/FaceIndex.lean) proves
constancy on each region and
[ExactCount](../topology/ArborescentTopology/ExactCount.lean) deduces
the count from the rank of the resulting integral span.

[CutCurve](../topology/ArborescentTopology/CutCurve.lean) removes a
crossing-free open interval from the projected circle. The remaining
closed interval has one fewer pair of identifications.
[MergeRooms](../topology/ArborescentTopology/MergeRooms.lean) compares
the actual regions before and after this deletion.
[TwoSides](../topology/ArborescentTopology/TwoSides.lean) and
[ProjectionSides](../topology/ArborescentTopology/ProjectionSides.lean)
prove that precisely the same two distinct regions touch each point of
an open strand between crossings. As a special case,
[Jordan](../topology/ArborescentTopology/Jordan.lean) proves that a
topological circle separates the sphere into two connected open sets
with the entire curve as their common frontier.

[AxesFrame](../topology/ArborescentTopology/AxesFrame.lean) and
[OrientedFrame](../topology/ArborescentTopology/OrientedFrame.lean)
place the upper and lower strands on the horizontal and vertical axes
of a local plane chart, with each coordinate increasing along the knot.
[FrameNeighborhood](../topology/ArborescentTopology/FrameNeighborhood.lean)
excludes all other strands on a sufficiently small square.
[Sectors](../topology/ArborescentTopology/Sectors.lean) and
[SectorPairs](../topology/ArborescentTopology/SectorPairs.lean) identify
the two incident regions on each half-axis. Adjacent sectors belong to
distinct regions. Opposite sectors may belong to the same region.

[CyclicStep](../topology/ArborescentTopology/CyclicStep.lean) and
[EdgeVisits](../topology/ArborescentTopology/EdgeVisits.lean) order the
two visits per crossing in one cycle. [EndFaces](../topology/ArborescentTopology/EndFaces.lean)
matches the pair of regions at both ends of each directed edge.
[AllRegions](../topology/ArborescentTopology/AllRegions.lean) proves
that every complementary region occurs at some corner. For every
projection of a circle with \(n>0\) crossings,
[`Projection.planar`](../topology/ArborescentTopology/ProjectionMap.lean)
assembles these data with the exact count of \(n+2\) regions.

[FreeSamples](../topology/ArborescentTopology/FreeSamples.lean) places
any finite list of sample points off the undercrossings on the upper
height graph. [FollowEdge](../topology/ArborescentTopology/FollowEdge.lean)
propagates agreement along an edge and through a crossing with both
incoming edges known. Deleting a feedback arc set leaves a source in
each nonempty induced subgraph. Thus for **every** feedback arc set
\(S\), [`Feedback.rank`](../topology/ArborescentTopology/FeedbackRank.lean)
proves \(1+\operatorname{rank}\pi_1(W)\le |S|\) for a standard double
cover with finitely generated fundamental group. This applies in
particular to all edges going backwards or staying level in any
ordering of the crossings.

**Packing directed cuts.** [Dicuts](../topology/ArborescentTopology/Dicuts.lean)
and [Uncross](../topology/ArborescentTopology/Uncross.lean) replace
crossing shores by their intersection and union without changing
how often each arc is used. [ShoreOrder](../topology/ArborescentTopology/ShoreOrder.lean)
and [DicutColor](../topology/ArborescentTopology/DicutColor.lean)
prove the coloring lemma by assigning distinct scores within a short
interval to the cuts using each arc.
[`Digraph.lucchesi_younger`](../topology/ArborescentTopology/LucchesiYounger.lean)
constructs a maximum packing of directed cuts and a hitting set of the
same cardinality in every finite weakly connected directed graph.
The proof follows the strategy of [Moles Gené, Chapter 2](https://diposit.ub.edu/server/api/core/bitstreams/b7139bf9-f491-41c2-9bb9-fbbc50adc354/content#page=22),
including a proof in Lean of the coloring step omitted there.

**The dual of a projection.** [DualArrows](../topology/ArborescentTopology/DualArrows.lean)
proves connectivity of the region graph. Initially the two local
orientations may disagree on an edge. [TwistedBoundary](../topology/ArborescentTopology/TwistedBoundary.lean)
uses a signed boundary operator that records these discrepancies.
The Euler count forces its cokernel over the rationals to be nonzero.
[CrossingSigns](../topology/ArborescentTopology/CrossingSigns.lean) and
[Coherent](../topology/ArborescentTopology/Coherent.lean) show that
the cokernel has dimension one and supplies a consistent choice of
orientations. [DualMap](../topology/ArborescentTopology/DualMap.lean)
expresses every rational circulation as differences of region potentials.
[DirectedCycle](../topology/ArborescentTopology/DirectedCycle.lean)
and [DualFeedback](../topology/ArborescentTopology/DualFeedback.lean)
use a level set of a potential to show that any set meeting every
directed cut of the dual is a feedback arc set of the projection.

**Oriented smoothing.** [PackedCover](../topology/ArborescentTopology/PackedCover.lean)
uses a potential increasing by one along every dual edge to show that
an optimal packing covers all edges. At each crossing the four regions
form a directed diamond. [DualTurns](../topology/ArborescentTopology/DualTurns.lean)
shows that a pair of edges meeting at the top or bottom of this diamond
must belong to the same cut in a nested packing.
[SeifertCycles](../topology/ArborescentTopology/SeifertCycles.lean)
defines the oriented smoothing as the permutation switching strands
at each arrival and proves every feedback arc set meets every orbit.
[SeifertFeedback](../topology/ArborescentTopology/SeifertFeedback.lean)
proves that one edge per orbit suffices. Thus the group of a standard
double has a generating set indexed by \(s-1\) elements.

**Affine region labels.** [CircleWeights](../topology/ArborescentTopology/CircleWeights.lean)
and [SmoothingChanges](../topology/ArborescentTopology/SmoothingChanges.lean)
give at least \(s-1\) independent relations on the \(c\) changes of
a balanced labeling across the oriented smoothing.
[AffineLabels](../topology/ArborescentTopology/AffineLabels.lean) and
[InvariantSpan](../topology/ArborescentTopology/InvariantSpan.lean)
prove that their rational span contains every difference of meridian
translations and is stable under the common linear part.
[`Coloring.dehn_bound`](../topology/ArborescentTopology/FullTranslations.lean)
proves \(d+s\le c+1\) for region assignments satisfying the Dehn
relations with a nonzero exponent and translations spanning a
\(d\)-dimensional rational vector space.

**Reading labels in the complement.**
[Visible](../topology/ArborescentTopology/Visible.lean) and
[VerticalCone](../topology/ArborescentTopology/VerticalCone.lean)
construct open sets visible from the two poles and contract each
to its pole. [VerticalPrimitives](../topology/ArborescentTopology/VerticalPrimitives.lean)
trivializes any flat group transport on these sets.
[Hidden](../topology/ArborescentTopology/Hidden.lean) identifies
the points of the complement missed by both sets. They lie strictly
between the strands at crossings.
[VerticalLabels](../topology/ArborescentTopology/VerticalLabels.lean)
compares the two trivializations over each complementary region and
shows that the transition is constant throughout its cylinder.

[CrossingHeight](../topology/ArborescentTopology/CrossingHeight.lean),
[CrossingBox](../topology/ArborescentTopology/CrossingBox.lean),
[BoxSides](../topology/ArborescentTopology/BoxSides.lean) and
[MiddlePatch](../topology/ArborescentTopology/MiddlePatch.lean)
construct local trivializations between the strands. The four
transitions satisfy the [Dehn relation](../topology/ArborescentTopology/CrossingRelation.lean).
[MatchLabels](../topology/ArborescentTopology/MatchLabels.lean),
[AllLabels](../topology/ArborescentTopology/AllLabels.lean) and
[RegionSubgroup](../topology/ArborescentTopology/RegionSubgroup.lean)
show that the ratios of region labels generate a subgroup to which
the entire transport reduces.
[AffineObstruction](../topology/ArborescentTopology/AffineObstruction.lean)
therefore gives \(d+s\le c+1\) for any affine transport on the
complement whose reductions all have nonzero exponent and translation
span of dimension \(d\).
[AffineLower](../topology/ArborescentTopology/AffineLower.lean)
combines this with the branched double bound to give \(d+2n\le c\)
for every projection of a knot with \(n>0\) nontrivial components
in its reduced forest. [AffineLoops](../topology/ArborescentTopology/AffineLoops.lean)
proves that any reduction contains a conjugate of the based holonomy.
[`Vertical.of_group`](../topology/ArborescentTopology/AffineSystem.lean)
therefore applies the bound directly to representations of the fundamental
group of the complement of a closed set in the three-sphere.
The following construction gives \(d=8n\) for signed sums.

**Transport on tangle balls.** [SewAway](../topology/ArborescentTopology/SewAway.lean),
[OffUnion](../topology/ArborescentTopology/OffUnion.lean) and
[OffRules](../topology/ArborescentTopology/OffRules.lean) glue flat
group transports on a closed union off a designated closed set.
[OffSquare](../topology/ArborescentTopology/OffSquare.lean) and
[OffEdges](../topology/ArborescentTopology/OffEdges.lean) construct
transport on the four-punctured sphere from one group element per
edge of its square model.
[OffShell](../topology/ArborescentTopology/OffShell.lean) and
[OffSlope](../topology/ArborescentTopology/OffSlope.lean) extend this
transport across a rational tangle complement whenever it admits a
primitive off the two slope arcs on the sphere.

[OffRows](../topology/ArborescentTopology/OffRows.lean),
[OffTable](../topology/ArborescentTopology/OffTable.lean) and
[OffPrimitive](../topology/ArborescentTopology/OffPrimitive.lean)
prove that finite lists of edge equations produce this primitive
for slopes of numerator 1 or −1.
[OffReflect](../topology/ArborescentTopology/OffReflect.lean) and
[OffDisk](../topology/ArborescentTopology/OffDisk.lean) compare the
transitions on the attaching disks, including the reflection.
[OffPair](../topology/ArborescentTopology/OffPair.lean),
[OffFilling](../topology/ArborescentTopology/OffFilling.lean),
[OffJoin](../topology/ArborescentTopology/OffJoin.lean) and
[OffClosure](../topology/ArborescentTopology/OffClosure.lean)
glue the tangle transports and recover the outside labels.
[`Coloring.pretzel`](../topology/ArborescentTopology/OffPretzel.lean)
uses the three lists for denominators 2, 3 and 5 on the actual
knot complement in the round sphere.

**Ten crossings for a single factor.**
[PretzelTables](../topology/ArborescentTopology/PretzelTables.lean)
reduces the tables to three group equations.
[EightSpace](../topology/ArborescentTopology/EightSpace.lean) and
[EightLabels](../topology/ArborescentTopology/EightLabels.lean)
give an explicit rational companion matrix and affine motions
satisfying all three equations.
[OffConnected](../topology/ArborescentTopology/OffConnected.lean),
[OffReduction](../topology/ArborescentTopology/OffReduction.lean),
[OffLarge](../topology/ArborescentTopology/OffLarge.lean) and
[OffMeridians](../topology/ArborescentTopology/OffMeridians.lean)
show that two particular motions must lie in every reduction up to
a common conjugation. [EightSpan](../topology/ArborescentTopology/EightSpan.lean)
uses them to produce translations by an entire basis.
[`Eight.ten`](../topology/ArborescentTopology/EightFactor.lean)
combines the resulting dimension bound with the smoothing count
and the ten-tile diagram, for both signs and all ambient isotopes.

**Exponents at a cut.**
[SmallMeridian](../topology/ArborescentTopology/SmallMeridian.lean)
constructs meridians inside arbitrary neighborhoods along a local
branch axis. [MeridianPropagation](../topology/ArborescentTopology/MeridianPropagation.lean)
shows that a local primitive of an abelian character at one point
of the knot gives one at every point. [MeridianUnit](../topology/ArborescentTopology/MeridianUnit.lean)
uses exactness on the three-sphere to rule this out for the exponent
modulo any modulus other than 1 in a spanning representation.
[CapWinding](../topology/ArborescentTopology/CapWinding.lean),
[CapPeriod](../topology/ArborescentTopology/CapPeriod.lean) and
[CapUnit](../topology/ArborescentTopology/CapUnit.lean) unwind the
diameter complement in the capping ball. Its generator has exponent
1 or −1, independently of the ball chart.

[CapRim](../topology/ArborescentTopology/CapRim.lean) proves that the
lifted punctured sphere is connected. [CapReduce](../topology/ArborescentTopology/CapReduce.lean)
extends reductions from that sphere to the diameter complement while
preserving the boundary values exactly. [OpenSpanning](../topology/ArborescentTopology/OpenSpanning.lean)
therefore preserves the full translation span when the cap is removed.

**Adding the dimensions.** [OffChange](../topology/ArborescentTopology/OffChange.lean)
and [OffReverse](../topology/ArborescentTopology/OffReverse.lean)
allow changes of local coordinates and reversal of the generator.
[CapGauge](../topology/ArborescentTopology/CapGauge.lean),
[CapAlign](../topology/ArborescentTopology/CapAlign.lean) and
[OpenAlign](../topology/ArborescentTopology/OpenAlign.lean)
match the two representations on the punctured sphere using a
common exponent. [MotionPair](../topology/ArborescentTopology/MotionPair.lean)
and [SpanningSum](../topology/ArborescentTopology/SpanningSum.lean)
place the two translation spaces in complementary summands and
show that every reduction sees both.
[OffParallel](../topology/ArborescentTopology/OffParallel.lean) and
[OffReference](../topology/ArborescentTopology/OffReference.lean)
handle the unknot in dimension zero. [OffDimension](../topology/ArborescentTopology/OffDimension.lean)
proves additivity of the constructed dimension for arbitrary
ball charts. [SignedDimension](../topology/ArborescentTopology/SignedDimension.lean)
gives \(8n\) independent translation directions. Together with
\(s\ge 2n+1\) and \(8n+s\le c+1\), this proves the required
\(10n\) lower bound. [ProjectionSharp](../topology/ArborescentTopology/ProjectionSharp.lean)
combines it with the upper bound and identifies both equality cases.

**Deformations of braids.** [PointBump](../topology/ArborescentTopology/PointBump.lean)
and [MovingSet](../topology/ArborescentTopology/MovingSet.lean) construct
homeomorphisms moving a finite configuration by small displacements.
[PageClearance](../topology/ArborescentTopology/PageClearance.lean)
and [MovingPage](../topology/ArborescentTopology/MovingPage.lean) keep
these motions inside the disk and fix its rim.
[PageChange](../topology/ArborescentTopology/PageChange.lean)
and [MovingTracks](../topology/ArborescentTopology/MovingTracks.lean)
extend arbitrary continuous deformations of distinct strands over
the pages, including the case of a cyclic permutation of the endpoints.
[BraidPairs](../topology/ArborescentTopology/BraidPairs.lean) gives
a relative isotopy for the tangle with fixed ends and a homeomorphism
of pairs for a closed braid.

[OpenPage](../topology/ArborescentTopology/OpenPage.lean) gives affine
coordinates in the open disk. [LineSlide](../topology/ArborescentTopology/LineSlide.lean),
[HeightSlide](../topology/ArborescentTopology/HeightSlide.lean) and
[StrandPriority](../topology/ArborescentTopology/StrandPriority.lean) let
the projected paths vary while a common choice of intermediate heights
prevents collisions. [StackedTracks](../topology/ArborescentTopology/StackedTracks.lean)
and [StackedPairs](../topology/ArborescentTopology/StackedPairs.lean)
relate concatenation to the sum and numerator operations.
[ThreePins](../topology/ArborescentTopology/ThreePins.lean) specifies the
two elementary interchanges. [ThreeSwaps](../topology/ArborescentTopology/ThreeSwaps.lean)
proves the three-strand braid relation by a relative isotopy.
[TangleClasses](../topology/ArborescentTopology/TangleClasses.lean) and
[PretzelWord](../topology/ArborescentTopology/PretzelWord.lean) prove that
the closures of \(X^3YX^5Y\) and \((XY)^5\) are ambiently isotopic.

[PageAngles](../topology/ArborescentTopology/PageAngles.lean) and
[BookSphere](../topology/ArborescentTopology/BookSphere.lean) identify
the radius-one-half circle on each page with a meridian of the product
torus. [ThreeOrbit](../topology/ArborescentTopology/ThreeOrbit.lean)
and [TorusBraid](../topology/ArborescentTopology/TorusBraid.lean)
place the \((3,5)\) curve on these circles as a rotating configuration.
[OrbitHeight](../topology/ArborescentTopology/OrbitHeight.lean),
[OrbitSlide](../topology/ArborescentTopology/OrbitSlide.lean) and
[OrbitBlocks](../topology/ArborescentTopology/OrbitBlocks.lean)
identify each third-turn with two successive elementary interchanges.
[`word_pair`](../topology/ArborescentTopology/TorusWord.lean) gives a
homeomorphism of pairs from the closed ten-letter word to the actual torus curve.
[CrossPolytope](../topology/ArborescentTopology/CrossPolytope.lean) and
[ChangeAxis](../topology/ArborescentTopology/ChangeAxis.lean) construct
two charts of the whole three-sphere with different braid axes.
[PretzelPages](../topology/ArborescentTopology/PretzelPages.lean) and
[TurnedBox](../topology/ArborescentTopology/TurnedBox.lean) compute
the coordinates of vertical twists in each of the three balls.
[BoxRays](../topology/ArborescentTopology/BoxRays.lean) relates a point
in each box to its coordinates on the new page. [WingProfile](../topology/ArborescentTopology/WingProfile.lean),
[WingOrder](../topology/ArborescentTopology/WingOrder.lean) and
[WingClock](../topology/ArborescentTopology/WingClock.lean) give paths
with strictly monotone time in the two outer boxes.
[WingRays](../topology/ArborescentTopology/WingRays.lean) and
[WingMatch](../topology/ArborescentTopology/WingMatch.lean) identify
their union on the new pages.
[RoofProfile](../topology/ArborescentTopology/RoofProfile.lean),
[RoofRays](../topology/ArborescentTopology/RoofRays.lean) and
[RoofMatch](../topology/ArborescentTopology/RoofMatch.lean)
do this for the remaining box.
[QuarterPaths](../topology/ArborescentTopology/QuarterPaths.lean)
and [PretzelSweep](../topology/ArborescentTopology/PretzelSweep.lean)
prove that the embedded systems of strands agree under the change
of axis. [WordSpan](../topology/ArborescentTopology/WordSpan.lean),
[TwoPins](../topology/ArborescentTopology/TwoPins.lean) and
[ReadSwing](../topology/ArborescentTopology/ReadSwing.lean)
read a crossing from the strand order and relative heights on an interval.
[ReadRoof](../topology/ArborescentTopology/ReadRoof.lean) checks the two
negative crossings. [WingOrderTable](../topology/ArborescentTopology/WingOrderTable.lean),
[WingOrders](../topology/ArborescentTopology/WingOrders.lean) and
[OddSwings](../topology/ArborescentTopology/OddSwings.lean) verify
the order and height conditions for both parametrizations of the
other two twists. [ReadWings](../topology/ArborescentTopology/ReadWings.lean)
identifies the tangles in the original coordinates with products
of three and five positive crossing tiles, relative to their boundaries.

[ReadRuns](../topology/ArborescentTopology/ReadRuns.lean) and
[ReadClosure](../topology/ArborescentTopology/ReadClosure.lean) identify
the closed braid on the new pages with the closure of \(X^3YX^5Y\).
[PretzelSlopes](../topology/ArborescentTopology/PretzelSlopes.lean)
computes the marked slopes of the original three tangles.
[Torus235](../topology/ArborescentTopology/Torus235.lean) composes the
homeomorphisms and uses reflection for the second sign. The reverse
implication for a presented knot follows from recognition of its standard
branched cover by the trefoil surgery. [TorusEquality](../topology/ArborescentTopology/TorusEquality.lean)
uses the fundamental group of the lifted ball decomposition to obtain
the converse for a sum with any number of factors.

**Free product rank.** [LabelledWalk](../topology/ArborescentTopology/LabelledWalk.lean)
and [SubdivideWalk](../topology/ArborescentTopology/SubdivideWalk.lean)
subdivide a generating set into loops labelled in two factors.
[EdgeSlide](../topology/ArborescentTopology/EdgeSlide.lean) and
[FoldWalk](../topology/ArborescentTopology/FoldWalk.lean) identify
vertices joined by a path in one factor with label 1. Each step
removes an edge while preserving all based loop labels.
[FoldNormal](../topology/ArborescentTopology/FoldNormal.lean) and
[FoldedFactors](../topology/ArborescentTopology/FoldedFactors.lean)
read off separate generating sets for the two factors after termination.
[`FreeJoin.rank`](../topology/ArborescentTopology/FreeRank.lean) proves
Grushko additivity for two finitely generated groups, using Mathlib's
`Group.rank`. [FiveRank](../topology/ArborescentTopology/FiveRank.lean)
computes the rank for free products of binary icosahedral groups.
[TraceRank](../topology/ArborescentTopology/TraceRank.lean) gives each
nonempty component a contribution of at least two by perfectness.
[ProjectionRank](../topology/ArborescentTopology/ProjectionRank.lean)
applies this to all projections of any ambient isotope.

**Switching band.** [SwitchBall](../topology/ArborescentTopology/SwitchBall.lean) embeds
the changing tile in the round three-sphere and gives the same exterior
diagram for both fillings. It identifies the entire inverse image of
the knot in that ball with the two edges of the embedded
[band](../topology/ArborescentTopology/CrossingBand.lean).
[BandPushoff](../topology/ArborescentTopology/BandPushoff.lean) moves the
core off the band on a specified side with the same end data for both
fillings. [MixedCrossing](../topology/ArborescentTopology/MixedCrossing.lean)
finds the unique mixed crossing in the local projection and computes
the signed area for the two choices.
[BandLinking](../topology/ArborescentTopology/BandLinking.lean)
sums these signs over arbitrary lists of oriented visits. Given a common
exterior contribution to the signed crossing sums, the change in linking
is the signed product of the traversal numbers.

The earlier `TwoFillings.Input` accepted a signature
functional invariant under congruence. [`Band.invariant`](../Proofs/ConwaySignature.lean)
now proves this for signature defined by maximal ranks of definite
restrictions. [`Raw.Splice.Data.input`](../Proofs/ConwayRawSplice.lean)
symmetrizes the two pairings and derives both dual witnesses from
perfectness. The remaining inputs include global Seifert surfaces and their
linking pairings with the common exterior counts, perfectness for these
fillings and the two invariant formulas.

For arbitrary tangles the paper uses [Mullins's formula in Eisermann (1)](https://msp.org/gt/2009/13-2/gt-v13-n2-p01-p.pdf#page=3)
twice and the [surgery formula in Lidman–Sivek (2.1)](https://arxiv.org/pdf/1507.04705#page=4)
with one coefficient shared with the reference. It derives that coefficient
as −48. The reference column comes from the words in `Exceptional.base`.
The annulus presentation and Fox identity are proved in the text.
[`Surgery.index`](../Proofs/ConwaySurgery.lean) also gives an alternative
argument using bounded signatures on a whole line of even fillings.

**Degree four.** The external inputs for the formal truncation are
[Bar-Natan–Lawrence (27), (29)](https://arxiv.org/pdf/math/0007045#page=21),
the [wheeled pairing in Massuyeau–Moussard, Theorem 3.1](https://arxiv.org/pdf/2001.03358v2#page=9)
and the [low-degree terms in Lemma 4.9](https://arxiv.org/pdf/2001.03358v2#page=15).
The paper identifies the one-dimensional connected space, the cyclic
orders and the symmetry factors. The tensor proof checks antisymmetry,
Jacobi, the two wheel traces and each matching. The four-wheel weights
are 12, 6, 12. The two connected matchings of a pair of two-wheels each
weigh 12. The other matching is disconnected and is excluded before
evaluation. In units of the basis diagram of [equation (4.1)](https://arxiv.org/pdf/2001.03358v2#page=12)
this gives coefficients 5/2 and 2.

There is a discrepancy within version 2 of the preprint. The display
after Figure 3 on [page 8](https://arxiv.org/pdf/2001.03358v2#page=8)
gives 1/24 for the four-vertex coefficient in the universal pairing.
The [proof of Proposition 4.4 on page 15](https://arxiv.org/pdf/2001.03358v2#page=15)
uses twice the square of the two-wheel coefficient. The direct computation
in `LMO.Tensor.constants` gives 2 × (1/48)² = 1/1152. This also reproduces
the standard splice correction in Example 4.5.

**Independent check of the scale.** The alternative computation in
`LMO.Params.normalized` uses lens evaluations at (2,3) and (5,7). The
four-box cut pairs (6,−1) with (35,6). Its standard splice has Alexander
coefficients 1 and 48 from the centred Fox sums. The two computations
agree on the three universal constants. The tensor route uses no lens
or splice evaluations to fix the Seifert scale.

**Remaining paper arguments.** These include the identification of the
abstract surfaces and covering spaces with the diagrams, the topological
surgery and invariant theorems cited above, reduction of arbitrary graph homology
spheres to the product gluings above and the passage from a marked forest to a homeomorphism
class. The geometric comparison of arbitrary spherical projections
of ambiently isotopic circles and the Section 8 span bound are verified.
The [fixed examples](README.md#verification)
provide additional arithmetic tests.

## Before submission

The manuscript records extensive use of OpenAI Codex for research,
proofs, examples, literature checks, exposition and formalization.
The work is unsigned. No independent human review has been recorded here.
Under the [journal's policies](https://msp.org/gt/about/journal/policies.html),
human authors must have made significant contributions, understand the
entire argument, take responsibility for the claims and confirm the full
disclosure. The [submission instructions](https://msp.org/gt/about/journal/submissions.html)
also require that at least one author has read and absorbed each cited
work. The formal checks cannot establish priority or make these attestations.
