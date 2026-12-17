# The Jones polynomial of arborescent knots and finiteness of graph homology spheres

[Read the working draft](../output/pdf/jones-arborescent.pdf) ·
[LaTeX source](jones-arborescent.tex) · [Figure generator](jones-figures.py) ·
[Lean verification and review guide](VERIFICATION.md)

This is an unsigned research draft for independent mathematical review.
The argument for arborescent knots occupies Sections 2 through 5.
It is independent of the three-manifold results in Sections 6 and 7.
Corollary 2.2 uses Lemma 6.1 and is optional for the crossing bound.
Section 8 constructs prime examples with unbounded multiplicities of
the second-order Jones coefficients.
Corollary 1.1 gives a stability bound for the crossing inequality
and for the lower bound in the comparison with the double cover.

## Rebuilding the paper

Run these commands from the repository root with Python 3, ReportLab
and a LaTeX installation including AMS classes, Latin Modern,
microtype, mathtools and hyperref. The figure generator creates its
own temporary directory.

```sh
python3 papers/jones-figures.py
pdflatex -halt-on-error -output-directory=tmp/pdfs papers/jones-arborescent.tex
pdflatex -halt-on-error -output-directory=tmp/pdfs papers/jones-arborescent.tex
pdflatex -halt-on-error -output-directory=tmp/pdfs papers/jones-arborescent.tex
mkdir -p output/pdf
cp tmp/pdfs/jones-arborescent.pdf output/pdf/jones-arborescent.pdf
```

## Verification

Run both Lean checks with the toolchain pinned in
[`lean-toolchain`](../lean-toolchain).

```sh
bash scripts/check-arborescent
bash scripts/check-topology
```

The first script compiles 73 standalone modules, rebuilds changed files and
their dependents on later runs, and audits 303 named statements.
The second script uses the [pinned Mathlib package](../topology/lakefile.toml)
and audits 6819 geometric declarations. Run the scripts in this order
on a fresh checkout.

[The detection theorem](../Proofs/ConwayCircle.lean) starts with
coefficientwise equality to 1. Its conclusion is a derivation by
explicit Conway moves ending at a crossingless circle.
[The geometric theorem](../topology/ArborescentTopology/Detection.lean)
turns this into an ambient isotopy of the round three-sphere for
every placement, with no restriction on expression depth.
[The oriented version](../topology/ArborescentTopology/Normalized.lean)
uses the signed crossing count and the
[state sum](../topology/ArborescentTopology/StateSum.lean) over
smoothings in the three-sphere for a single cycle.
[The exact criterion](../topology/ArborescentTopology/JonesOneIff.lean)
proves that this polynomial equals 1 if and only if the knot is ambiently
unknotted. [The converse for every marking](../topology/ArborescentTopology/PlacedCriteria.lean)
uses the fundamental group of the standard branched cover and the
value and derivative at 1. [The main theorem](../Proofs/ConwayMain.lean) derives
the marked drawing, its bounds, the equality cases for the charged
cost and the stability estimates directly from the input expressions.
[The projection theorem](../topology/ArborescentTopology/Spherical.lean)
constructs a regular projection for every closed diagram, with exactly
one double point per crossing ball. The [global crossing bound](../topology/ArborescentTopology/ProjectionTheorem.lean)
applies to the minimum over the whole ambient isotopy class of a
connected knot with a determinant-one Conway presentation, including
arbitrary vertical cuts. [The sharpness proof](../topology/ArborescentTopology/TorusEquality.lean)
characterizes equality by connected sums of \(T(3,5)\) and its mirror.
[The identification](../topology/ArborescentTopology/Torus235.lean)
uses a homeomorphism of the ambient three-sphere carrying the branch
set onto an explicit curve on the product torus.
The minimum is exactly \(10n\) for \(n\) such factors, including zero.
[The finiteness proof](../Proofs/ConwayForest.lean) retains the edge
matrices and the marked-point translations. The Section 8
[common moments and distinctness](../Proofs/ConwayFamilyJets.lean)
and [span](../Proofs/ConwaySpan.lean) now hold for the oriented state sums
of the [embedded family](../topology/ArborescentTopology/SeriesKnots.lean)
for every positive integer.
[The projection comparison](../topology/ArborescentTopology/AmbientJones.lean)
proves invariance of all the Jones coefficients for ambiently isotopic
projected circles. [The family bound](../topology/ArborescentTopology/ConwayJones.lean)
gives \(7n+6\le c(K_{n,n})\le11(n+1)\) over the entire ambient isotopy
class. [The splice torus](../topology/ArborescentTopology/SeriesIncompressible.lean)
in each family cover injects on the full fundamental group. This proves
nontriviality of all the embedded knots. [The primeness proof](../topology/ArborescentTopology/SeriesPrime.lean)
straightens one of the two arcs relative to the boundary in every
collared ball decomposition. It allows arbitrary summands and uses
no general Smith theorem. For each fixed \(n>0\),
[the representation count](../topology/ArborescentTopology/SeriesSeparation.lean)
separates all \(n+1\) branched-cover groups and hence the knots even
up to mirror. It uses no polynomial invariance theorem.

For primitive arborescent tangle exteriors, the
[Alexander coefficient](../topology/ArborescentTopology/AlexanderIndex.lean)
comes from the meridian acting on the rational dual of the abelianized
commutator subgroup. [The splice proof](../topology/ArborescentTopology/AlexanderSplice.lean)
gives the curvature correction for a cut between two such diagrams
without assuming a surgery formula.

[The proof map](VERIFICATION.md) gives the precise remaining gaps.
Theorems A through D still rely on paper arguments about the splice formula for arbitrary
tangles, realization of graph manifolds and the LMO invariant.

The following three checks need only the Python standard library.
They use a fixed list of diagrams.

```sh
python3 -S scripts/tangle-second-order.py
python3 -S scripts/jones-crossing-bound.py
python3 -S scripts/jones-conway-splice.py
```

* The [first check](../scripts/tangle-second-order.py) uses raw Laurent
  brackets to verify cyclic triples, gluings and a filling polynomial.
* The [tree check](../scripts/jones-crossing-bound.py) builds diagrams
  from local columns, shortens the edge maps, roots each nontrivial
  example at opposite ends and compares the resulting curvature with
  the sum over paths.
* The [splice check](../scripts/jones-conway-splice.py) tests the constants
  in the LMO calculation, the signed filling family and the splice
  of two covering exteriors. It also checks the entire normalized
  Laurent polynomial for all 18 examples in Section 8 with
  \(n\in\{1,2,4,7\}\).

## Guide to the geometric arguments

1. Lemma 5.1 gives a deformation from a shear to a single half
   twist. Lean computes the offset of each balanced collar, the maps
   on the pillowcase, their inverses and the joint estimate across
   the folds. It checks the disk coordinates and the central half turn.
2. Lemma 6.1 compares just two fillings. The symmetrized forms are
   integrally congruent. The surgery sign and scaling cancel against
   a single trefoil calculation.
3. Theorem D and Lemma 7.1 use a direct tensor calculation. The
   alternative lens and four-fibre calibration gives the same constants.
   The [verification guide](VERIFICATION.md) records the differing values
   on pages 8 and 15 of the cited preprint and the matching calculation.
4. Section 7.2 constructs the covering involution of a connector.
   Its homology presentation and the normalized meridian and fibre
   coordinates for both hands in Proposition 8.1 are checked in Lean.
   [MeridionalAnnuli](../topology/ArborescentTopology/MeridionalAnnuli.lean)
   constructs the filling disks at every level of the attaching annulus.

The manuscript includes an AI disclosure. No independent review or
authorship attestation is recorded.

The [results index](../RESULTS.md) places the draft among the other
research directions. The original notes give further detail on
[rational estimates](../notes/jones-arborescent-curvature.md),
[drawing the tree](../notes/jones-crossing-bound.md) and
[the covering manifolds](../notes/jones-conway-splice.md).
