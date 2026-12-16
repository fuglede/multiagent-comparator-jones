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

Run the standalone Lean check with the toolchain pinned in
[`lean-toolchain`](../lean-toolchain).

```sh
bash scripts/check-arborescent
```

It builds the manuscript modules and rechecks only changed files and
their dependents on later runs. It prints a dependency audit for 61
selected theorems. [The proof map](VERIFICATION.md) explains the
inputs to the formal statements, including the geometric steps which
remain paper arguments. None of Theorems A through D has a complete
formal proof about knots or three-manifolds.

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

## Review priorities

1. In Lemma 5.1 check that the collar isotopies and the half turns
   realize the marked maps whose words Lean constructs.
2. In Lemma 6.1 check the orientation of the surgery line and its
   calibration on the trefoil exterior.
3. In Lemma 7.1 check the connected degree-two normalization against
   equations (27) and (29) of Bar-Natan and Lawrence and Example 4.5
   of Massuyeau and Moussard. The draft uses twice the coefficient
   in equation (4.1) of the latter paper.
4. In Proposition 8.1 check that the annuli for the horizontal sums
   lift to meridional annuli. This is used to prove primeness.
5. Before submission, a human author must check the full proof, priority
   and sources. The draft includes an AI disclosure and makes no
   authorship or independent-review attestation.

The [results index](../RESULTS.md) places the draft among the other
research directions. The original notes give further detail on
[rational estimates](../notes/jones-arborescent-curvature.md),
[drawing the tree](../notes/jones-crossing-bound.md) and
[the covering manifolds](../notes/jones-conway-splice.md).
