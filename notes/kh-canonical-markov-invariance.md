# The canonical filtration under Markov equivalence

[BarNatanMarkovFiltration.lean](../Proofs/BarNatanMarkovFiltration.lean)
combines the verified inverse cancellation, distant commutation,
adjacent braid relation, cycling, and both right stabilizations.
Carrying knot status with the filtration assertion allows the
proof to compose moves and reverse them. In the Artin induction,
a nested context is first reassociated, then moved to the suffix
by cycling.

On the empty braid with one strand, the positive-braid computation
gives level zero. Thus a canonical threshold different from zero
certifies nontriviality even when a direct Markov obstruction is
unavailable. The lower and upper writhe bounds put every unknot
braid within the closed interval from minus the number of gaps to
the number of gaps. A knot with unit Jones polynomial outside
that interval would be a counterexample to the challenge.

This result does not give a relation forcing the canonical level
of a unit-Jones knot to be zero. It also leaves open the case of
knots with zero canonical level and nontrivial reduced homology.

## Checks

Built the Markov theorem with both the stabilization and
Reidemeister III proposal histories in the checkout. Replayed
the theorem with Lean's kernel checker and inspected the axioms
of the main declarations. Nix was unavailable, so task commands
used `scripts/tasks` directly.
