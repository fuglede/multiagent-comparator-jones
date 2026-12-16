# What Lean verifies in the arborescent paper

[Working draft](../output/pdf/jones-arborescent.pdf) · [Source](jones-arborescent.tex) · [Examples and PDF build](README.md)

**The strongest formal statements are `Assembly.main`, `Stability.deficits`,
`Surgery.splice` and `LMO.Params.normalized`.** They are theorems about
marked tree presentations, rational Taylor coefficients, and explicitly
specified surgery and wheel data. Theorems A through D about knots and
manifolds still rely on mathematical arguments outside Lean.

## Reproduction

Run `bash scripts/check-arborescent` from the repository root with the
[pinned Lean](../lean-toolchain). The [script](../scripts/check-arborescent)
uses only Lean's standard distribution. It compiles 17 modules on first
use, then rebuilds files whose source, imports or toolchain have changed.
It leaves the main Lake build alone. On every run it checks the number
of reports and the transitive axiom dependencies of 61 named statements.
The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`.
In particular, `sorryAx` and additional postulates fail the check.
The generated files are `.lake/arborescent/PaperAudit.lean` and
`.lake/arborescent/axioms.txt`.

A dependency audit cannot tell whether a statement has the right hypotheses.
Start by reading the definitions and the types of the four statements above.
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
| Theorems A–C | [`Assembly.Picture.draw`, `Assembly.main`](../Proofs/ConwayAssembly.lean), [`Connector.paper`, `Connector.level_one`](../Proofs/ConwayConnector.lean) | There is a system of words with total cost \(d\) satisfying \(24d\le5\kappa\), \(2d\le63L\) and \(48L\le\kappa\le288L\). The zero, equality and level-one implications hold for the recursive scores. |
| Corollary 1.1 | [`Stability.remainder`, `Stability.deficits`](../Proofs/ConwayStability.lean) | Removing only isolated extremal terms preserves both numerical deficits for the charged cost. The remaining words have cost \(d'\) with \(4d'\le 5(\kappa-48L)\) and \(4d'\le5\kappa-24c\) for any \(c\) bounded above by the original charged cost. |
| Lemma 6.1 and Theorem D | [`Surgery.longitude`, `Surgery.index`, `Surgery.splice`](../Proofs/ConwaySurgery.lean) | A family of primitive fillings identifies the longitude coordinate. Two bounded signature equations with the same surgery response force \(m=12a_2\). The cut identity and standard splice correction then give the factor 288 and additivity of \(\kappa-288L\). |
| Lemma 7.1 | [`LMO.Params.universal`](../Proofs/SeifertWheels.lean), [`LMO.four_boxes`, `LMO.fox_jets`, `LMO.Params.normalized`](../Proofs/SeifertCalibration.lean) | Truncated wheel multiplication gives (7.1). Two lens evaluations and one splice determine all three constants, including the sign. The calculation uses neither a supplied three-fibre value nor the Jones–Casson calibration. |

## Where the mathematical argument enters

### From diagrams to marked trees

* The paper supplies the bracket interpretation of the two matchings,
  isotopy invariance, rational tangle classification, reduction of integral
  and infinite leaves, and the conversion of a knot to a reduced tree.
  `Assembly.Picture` records a reduced presentation with the incidence
  information and the actual translation of each gluing after balanced
  collar twists. A frame has one triple of shifts with sum zero.
* `Assembly.main` constructs words for that data. It counts a unit shear
  as one crossing and a turn or residual half turn as zero. Check the
  identification of the marked sphere with the pillowcase in Lemma 5.1
  against Farb–Margalit §2.2.5. In particular the permutation must be
  corrected **after** the shortened word. Passing from this syntax to
  the same knot with at most that many crossings is the geometric step.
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

* `Surgery.Line` is the exact cleared equation (6.2) on even fillings.
  Review the fixed writhe correction, bounded signatures and the common
  choice of oriented slopes. The external inputs include
  [Mullins's formula in Eisermann (1)](https://msp.org/gt/2009/13-2/gt-v13-n2-p01-p.pdf#page=3)
  and the [surgery formula in Lidman–Sivek (2.1)](https://arxiv.org/pdf/1507.04705#page=4).
  The elimination of the common response is formalized.
* In [Bar-Natan–Lawrence (27), (29)](https://arxiv.org/pdf/math/0007045#page=21)
  the multiplicities are the paper's \(q_i\). Check the wheel input,
  inverse Euler number and connected projection in the basis of
  [Massuyeau–Moussard (4.1) and Example 4.5](https://arxiv.org/pdf/2001.03358#page=12).
  `LMO.Params` models the terms through internal degree four, leaving
  the contraction weights arbitrary. The published surgery and splice
  theorems and their application to these manifolds are external.
* The two lens evaluations are at \((2,3)\) and \((5,7)\). The four-box
  cut pairs \((6,-1)\) with \((35,6)\). Its standard splice has Alexander
  coefficients 1 and 48 from the centred Fox sums. The annulus presentation
  and the Fox identity are justified in Lemma 6.1. The factor of two in
  \(L=2\lambda_2\) turns \(\Delta_X''(1)\Delta_Y''(1)/8\) into the product
  of the two \(a_2\) values.
* The realization of graph homology spheres, finiteness of diagrams of
  bounded size, and the primeness and polynomial argument in Section 8
  remain paper proofs. The [fixed examples](README.md#verification)
  provide independent arithmetic tests of the formulas.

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
