# Ordinary reduced Khovanov invariance

The canonical Bar–Natan filtration can certify that a braid is nontrivial
when its canonical level differs from the unknot's. Ordinary reduced
Khovanov rank offers an additional certificate once the rank is known to be
invariant under all of the specified Markov moves.

Lean proves that an equivalence of the graded homology preserves the full
list of bidegrees returned by finite cancellation, up to permutation.
For each bidegree the normal form identifies the homogeneous classes with
Boolean vectors on the surviving basis of that degree. The number of
vectors is an injective function of the number of generators.

For distant commutation, the existing Bar–Natan state bijection preserves
both degrees and preserves the quantum-degree-zero part of the differential.
For cycling, composing the basepoint transport and the state bijection gives
an invertible filtered chain map in both directions. Its component at each
fixed quantum degree induces the graded equivalence. Cycling a prefix
reduces distant commutation in a surrounding word to commutation at the
front. These arguments apply to arbitrary braid words in the stated contexts.

Lean also proves that the same slicing construction carries a filtered
chain homotopy equivalence to a graded ordinary homology equivalence. The
chain homotopies can lower homological degree by one and must preserve the
quantum filtration. Inverse-crossing cancellation is the remaining ordinary
Markov comparison. Lean verifies that this last comparison suffices for full
Markov invariance and computes the unknot's degree table as the singleton
`[(0, 0)]`.

The Reidemeister III monomial model now has explicit projection, inclusion,
and contraction maps for its two unit pivots. Lean proves that comparison
through the exchanged surviving summands commutes with the differential,
preserves the filtration, and has the displayed contraction as its inverse
homotopy in each direction. Transport through the concrete monomial charts
preserves homological degree, with the contraction lowering it by one.
Taking fixed quantum degrees then proves `homologyDegrees_braid_front`
for the positive three-crossing braid relation and arbitrary common suffix.
Cycling handles arbitrary surrounding words.

For right stabilization, the vertical and cap-cup coordinates give
explicit inclusions, retractions, and contractions for both signs.
The cap-cup state retains the old circle weights. The vertical state adds
one free label, and the change of basis factors over that extra circle.
These formulas verify the filtration and homological degrees of the
monomial maps. Lean proves ordinary invariance under both stabilizations.

The modules were compiled with Lean 4.36.0 and replayed with
`leanchecker --verbose`. The two move theorems use only `propext`,
`Classical.choice`, and `Quot.sound`.
