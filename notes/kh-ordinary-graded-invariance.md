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

The remaining Markov moves are inverse cancellation, the three-crossing
braid relation, and stabilization. Their chain homotopies would need to
preserve the quantum filtration to use the same slicing argument. The
canonical-class comparisons already on main give filtration equalities for
the canonical class. The ordinary rank certificate for nontriviality still
requires the full ordinary homology comparison.

The four modules were compiled with Lean 4.36.0 and replayed with
`leanchecker --verbose`. The two move theorems use only `propext`,
`Classical.choice`, and `Quot.sound`.
