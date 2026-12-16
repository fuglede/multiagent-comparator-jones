# The Jones polynomial of arborescent knots and finiteness of graph homology spheres

[Read the working draft](../output/pdf/jones-arborescent.pdf) ·
[LaTeX source](jones-arborescent.tex) · [Figure generator](jones-figures.py)

This is an unsigned research draft for independent mathematical review.
The argument for arborescent knots occupies Sections 2 through 5.
It is independent of the three-manifold results in Sections 6 and 7.
Corollary 2.2 uses Lemma 6.1 and is optional for the crossing bound.
Section 8 constructs prime examples with unbounded multiplicities of
the second-order Jones coefficients.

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

The existing Lean modules [TangleSecondOrder](../Proofs/TangleSecondOrder.lean)
and [TangleRationalBound](../Proofs/TangleRationalBound.lean) cover
portions of the algebra in Sections 2 and 3. The diagram isotopies,
path estimates and three-manifold arguments are paper proofs. The
checks do not supply a formal proof of any of the four main theorems.

## Review priorities

1. In Lemma 5.1 check the simultaneous changes of marking, the
   adjoint rule and the retained half turns in the four-pointed sphere.
2. In Lemma 6.1 check the orientation of the surgery line and its
   calibration on the trefoil exterior.
3. In Lemma 7.1 check the connected degree-two normalization against
   equations (27) and (29) of Bar-Natan and Lawrence and Example 4.5
   of Massuyeau and Moussard. The draft uses twice the coefficient
   in equation (4.1) of the latter paper.
4. In Proposition 8.1 check that the annuli for the horizontal sums
   lift to meridional annuli. This is used to prove primeness.

The [results index](../RESULTS.md) places the draft among the other
research directions. The original notes give further detail on
[rational estimates](../notes/jones-arborescent-curvature.md),
[drawing the tree](../notes/jones-crossing-bound.md) and
[the covering manifolds](../notes/jones-conway-splice.md).
