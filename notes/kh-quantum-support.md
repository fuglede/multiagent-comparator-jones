# Quantum parity and Jones support

The oriented resolution takes bit zero for each positive crossing and
bit one for each negative crossing, so every row is vertical. The number
of free circles equals the number of braid gaps, since each component
contains exactly one top vertex and the reduction marks one component.
The cube height at this resolution is the number of negative crossings.
The quantum shift is therefore the writhe.

Along a zero-to-one edge the height rises by one and the free-circle
count changes by one. Their sum has constant parity. In the label
Laurent polynomial, each free circle contributes one odd exponent,
so the shifted reduced coefficients all have quantum parity
`(writhe + gaps) % 2`. The Euler–Jones normalization sends a quantum
degree `j` to an exponent `-2 * j` in the variable `A`.

Prepending an adjacent transposition swaps the two successors at
its input columns in the strand permutation. The directed cut lemma
changes the permutation component count by one. The identity
permutation starts with one component per strand, and the knot
condition gives a single component at the end. Consequently the
crossing count and gap count have the same parity for knots. The
writhe has the parity of the crossing count, so the common quantum
parity for knots is even.

The support theorem and the existing interval theorem reduce the
unit-polynomial condition for a knot to exponents `4 * k` inside that
interval. This establishes a smaller comparison domain for exact
searches and certifies the parity convention on the reduced chain
groups used for cancellation arguments.

Verified with `lake build Proofs.KhovanovAdequacy` and individual
`lake env leanchecker -v` replays of `Proofs.ClosurePermutation`,
`Proofs.ResolutionComponents`, and `Proofs.KhovanovAdequacy`.
The new results use `propext`, `Quot.sound`, and
`Classical.choice`.
