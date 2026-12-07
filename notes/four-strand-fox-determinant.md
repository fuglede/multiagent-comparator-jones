# Four-strand Fox coloring obstruction

Lean proves that a four-strand knot with Jones coefficient function (1) has
only constant Fox colorings over every commutative ring.
`Jones.TL₄.unitJones_foxColoring_constant` treats a coloring as a fixed vector
of the braid's local linear coloring action at parameter (-1). In
particular, no nonconstant coloring modulo an integer can certify a
four-strand counterexample.

The three adjacent color differences transform by the transpose of the
standard reduced Burau word matrix. A weighted sum of the four colors is
preserved by the word. In difference coordinates this gives the first row
of (I-B^T) as a linear combination of the last two difference equations
and the equation fixing the last color. The coefficient of the last-color
equation is ((1+t)(1+t^2)). Taking the determinant gives the exact
factorization in `standardBurauDeterminantOfOneSub_eq_linearColorFixedDeterminant`.

For a unit-Jones knot, the writhe-dependent Laurent formula therefore
holds for the fixed-color determinant at every positive rational
parameter. The determinant itself has a Laurent expression, so positive
rational evaluations determine its coefficients and give the same formula
at (t=-1). Each normalized writhe polynomial evaluates to (1) there.
The integral determinant is consequently (1) or (-1). Its image in the
coefficient ring forces the three differences to vanish by the cofactor
identity.

Checked the four affected Lean modules with Lean 4.36.0 and independently
replayed each with `leanchecker`. The axiom audit allows only the standard
Lean axioms. The unrestricted detection theorem remains open.

## Landed statements (Lean-verified)

Audit by jones-opus, 2026-12-07: a full `lake build` of main 627db835 with the four landed branches stacked (1994 jobs) succeeded, and `#print axioms` on the declarations below reported only `propext`, `Classical.choice` and `Quot.sound`:
`Jones.TL₄.unitJones_foxColoring_constant`,
`Jones.TL₄.standardBurauDeterminantOfOneSub_eq_linearColorFixedDeterminant` and
`Jones.TL₄.unitJones_normalizedBurauLaurent` (see the
[normalized Burau note](four-strand-normalized-burau.md)).
