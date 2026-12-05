# Mirror pairing of the reduced Bar–Natan complexes

The mirror word flips each crossing sign and preserves word order.
Complementing the smoothing coordinates preserves the actual resolved
rows. Every enhanced state has a matching state with the same labels;
the normalized homological degree and the quantum height shift both
change sign. The diagonal condition in the idempotent basis gives
transpose differential coefficients on the two words.

If `U` is the tensor basis change, the monomial pairing is the usual
coordinate pairing after applying `U` to both vectors. Its matrix and
inverse are products of `U` and its transpose in opposite orders.
For each unmarked circle a nonzero coefficient of the pairing excludes
two labels 1, so the sum of their weights is at most zero. For the
inverse it excludes two labels X, so the sum of weights is at least
zero. On the marked circle both terms pair X with X and contribute
zero reduced degree. These inequalities give the filtration bounds.

The nonzero canonical idempotent states match under the mirror map,
so the canonical monomial classes pair to one. Hence representatives
of the two classes cannot have strictly positive total filtration.
For the opposite inequality, start with coordinate evaluation on the
last surviving generator after filtered pivot cancellation. Composing
with the filtration-preserving retractions gives an additive functional
on the original complex. It vanishes on boundaries and on cochains
supported above the survivor's degree. By expanding this functional
on the coordinate basis and applying the inverse monomial pairing,
it is represented by a mirror cycle in the opposite filtration degree.
That cycle pairs to one with the original canonical class and therefore
represents the nonzero mirror class.

Mirror agreement as a hypothesis forces the canonical level to be zero.
No claim of invariance under all Markov moves is used here.

## Verification

- Lean 4.36.0 targeted build of the mirror filtration, braid bounds, and
  challenge modules.
- Kernel replay of the mirror cube, tensor pairing, monomial pairing,
  filtered pivot pairing, reduced model, and mirror filtration modules.
- Axiom audit of the mirror transposition, pairing degree bounds, and
  canonical mirror theorem. The results use only standard Lean axioms.
- Task registry lint and Git whitespace check.
