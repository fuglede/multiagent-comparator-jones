# Knot and monomial factors at a singleton cut

Cycling and distant commutations preserve the number of components
of the unsmoothed closure. The proofs apply the same graph lemmas
used for the bracket to rows with crossed routing.
[Component-preserving grouping](../Proofs/GeneratorCut.lean)

At the grouped cut, replace the crossed seam by its vertical
resolution and add one edge joining the two top seam vertices.
Each original crossed edge is represented by a path in this
augmented graph. Hence a connected original graph gives a
connected augmented graph. The added edge joins distinct
components because the vertical seam separates the intervals.
Together with the additive vertical count, this forces both
interval closures to have exactly one component.
[Knot factors](../Proofs/SingletonCutCircles.lean)

For the coefficient convolution, first form the finite set of
degrees whose total coefficient is nonzero. The lowest degree of
the product comes from the two lowest degrees, and the same
holds for the highest degrees. Multiplication in the integers
makes both extreme coefficients nonzero. If the convolution is
one, the extremes both occur in degree zero. Each factor must
then be a single monomial, with coefficient either 1 or -1. The
coefficients have the same sign and the degrees are opposite.
[Laurent units](../Proofs/LaurentUnits.lean)

Combining these arguments with the singleton-cut product gives
the stated reduction for any generator with multiplicity one.
The next polynomial obligation is to show that a knot whose
Jones polynomial is a monomial has the unit polynomial. Its
value and first derivative at A = 1 would suffice.
[Combined theorem](../Proofs/SingletonCutMonomials.lean)
