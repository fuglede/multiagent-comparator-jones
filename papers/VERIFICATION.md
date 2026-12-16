# What Lean verifies in the arborescent paper

[Working draft](../output/pdf/jones-arborescent.pdf) · [Source](jones-arborescent.tex) · [Examples and PDF build](README.md)

**The formal proofs cover algebra, boundary maps and specified models of
covering spaces and invariants.** Theorems A through D about knots and
manifolds also use topological arguments in the paper. For the crossing
bound start with `Assembly.main` and `Pillow.Path.original`. For the splice
and normalization start with `Boundary.splice`, `TwoFillings.splice` and
`LMO.Tensor.seifert`. The hypotheses of these statements matter as much as
their conclusions.

## Reproduction

Run `bash scripts/check-arborescent` from the repository root with the
[pinned Lean](../lean-toolchain). The [script](../scripts/check-arborescent)
uses only Lean's standard distribution. It compiles 29 modules on first
use, then rebuilds files whose source, imports or toolchain have changed.
It leaves the main Lake build alone. On every run it checks the number
of reports and the transitive axiom dependencies of 135 named statements.
The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`.
In particular, `sorryAx` and additional postulates fail the check.
The generated files are `.lake/arborescent/PaperAudit.lean` and
`.lake/arborescent/axioms.txt`.

A dependency audit cannot tell whether a statement has the right hypotheses.
Start by reading the definitions and the types of the statements above.
Most names below are in `Jones.Arborescent`. The two older tangle files use
`Jones.TL₂.SecondOrder`.

## Proof map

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

## Where the mathematical argument enters

### From diagrams to marked trees

* The paper supplies the bracket interpretation of the two matchings,
  isotopy invariance, rational tangle classification, reduction of integral
  and infinite leaves, and the conversion of a knot to a reduced tree.
  `Assembly.Picture` records a reduced presentation with the incidence
  information and the actual translation of each gluing after balanced
  collar twists. A frame has one triple of shifts with sum zero.
* `Assembly.main` constructs words for that data. It counts a unit shear
  as one crossing and a turn or residual half turn as zero. For any one
  edge, `Pillow.Path.original` starts a step earlier, with the old map and
  the two collars. It computes the translation, including the contribution
  of each turn, and agrees with the recharted gluing on the full quotient.
  This step uses the shortening construction in `Assembly.Edge.draw`.
* The quotient identifies points related by a sign and even integral
  translations. The model uses ordered rings with a choice of representatives
  modulo two. For real coordinates one can use the integer part of half
  the first coordinate. The relation `Near` uses pairs of representatives
  within a given distance in the sup norm. Each letter of cost one
  multiplies the bound by five, even across a fold. The forward and
  inverse estimates descend without a continuous choice of lifts.
  `Disk` uses twice the angular variable to avoid division. The paper
  identifies the real quotient with the four-pointed sphere, extends
  polar coordinates by rays inside the polygon and passes from the
  boundary isotopy to gluing of tangle balls. General markings use the
  pillowcase description in Farb–Margalit §2.2.5.
* The scores of a `Tree.Presentation` are defined recursively using the
  two splice laws. The paper identifies them with the curvature and
  the connected LMO coefficient by cutting actual tangles. The proof of
  Proposition 4.2 gives the equivalent sum over unordered paths. Lean uses
  the recursion directly. Its units are \(m/12\) and \(C(P)/288\).
* `Triple.Cap` accepts scalar data for the vanishing, ordinary or signed
  cases. `Box.compare` constructs the ordinary case from jets with exponent
  and descent witnesses, the reciprocal-denominator range and the signed
  determinant equation. The paper constructs those witnesses for rational
  tangles and reduces the remaining slopes to the signed family. Lean
  does not classify an arbitrary topological tangle or derive its
  particular cap from a diagram automatically.
* At equality Lean forces isolated \(2,3,5\) triples of curvature 48.
  At level one it forces one \(2,3,5\) triple or a single edge with two
  \(2,3\) leaf pairs, allowing empty summands. Identification with
  \(T(3,5)\), the Poincaré sphere and trefoil splices is geometric.
  The converse crossing equality uses [Diao's result on crossing numbers](https://doi.org/10.1142/S0218216504003524).
  The stability proof only uses subadditivity. The paper counts internal
  exceptional vertices using (4.4). Lean charges their loss to the
  outward index at each step, including the case of a zero denominator.

### From coverings to surgery and LMO data

**Peripheral data.** For an arbitrary tangle the input to
`Boundary.recover` consists of three squared filling orders. The paper
gets these from the determinant of a branched cover and the meridian of
a rational box. The proof checks the reflection for the numerator
pairing. In the product model of Section 7.2, `Pants.cyclic` instead
constructs inverse maps between the quotient by two meridian relations
and the integers. `Pants.join` proves the peripheral interchange for two
such exteriors using just the signed unit pairing and the gluing
matrix. The product and its involution are constructed in the text.

**Two fillings.** Read `TwoFillings.Input` for the precise assumptions.
The paper identifies the two diagrams with a single band twist, gives
the common writhe correction, and uses unimodularity to produce integral
duals of the traversal functional. Lean constructs the inverse change
of basis. It assumes signature is invariant under integral congruence.
It uses [Mullins's formula in Eisermann (1)](https://msp.org/gt/2009/13-2/gt-v13-n2-p01-p.pdf#page=3)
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
surgery and invariant theorems cited above, realization of graph homology
spheres, finiteness of diagrams of bounded size and the primeness and
polynomial argument in Section 8. The [fixed examples](README.md#verification)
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
