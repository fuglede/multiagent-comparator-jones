# Canonical filtration cutoffs from ordinary Khovanov bidegrees

Start with the ordinary reduced homology bidegrees, with multiplicity.
For a proposed surviving quantum degree, first remove one copy of that
degree in homological degree zero. Write \(P_i\) for the alternating
rank sum through degree \(i\), with positive sign at the endpoint. Write
\(U_i(q)\) for the rank in degree \(i\) and quantum degrees at least
\(q\). In every pairing of the remaining degrees, \(P_i\) is the
number of pairs whose source is in degree \(i\). Thus
\(U_i(q) \le P_{i-1} + U_{i+1}(q+2)\).

Lean proves the converse for any finite bidegree table. Choose the
lowest occupied homological degree. Take a source of highest quantum
degree in that column and a target of highest quantum degree in the
next column. The inequality at the source's quantum degree guarantees
that the target exists and rises by at least two. Erasing these two
entries preserves all the inequalities. At sufficiently large quantum
cutoffs, the inequalities also give nonnegativity of the signed
prefixes. Induction on the number of entries gives the pairing.

For ordinary homology of a knot, the finite scan checks the occupied
homological degrees and each observed quantum degree and its shift by
minus two. Lean proves that a passing scan is equivalent to existence of
some degree pairing with the proposed survivor. For actual filtered
homology the canonical level appears in the list of feasible survivors.
A singleton list determines its exact value. At proposed level zero,
a failure certifies nontriviality. The exact Jones and knot tests turn
a successful nontriviality check into a counterexample.

Changing a proposed surviving quantum degree changes the cutoff
inequalities only in homological degrees zero and minus one. In degree
zero, a positive deficit calls for removing a generator at or above the
cutoff. In degree minus one, a tight inequality forbids removing a
target at or above its shifted cutoff. For a knot, both rules together
give one quantum interval intersected with the occupied degree-zero
bidegrees. `survivingDegreesInCutoffInterval_eq` proves that computing
these two bounds once gives the same list as rerunning the full scan for
each candidate survivor.

The greedy proof produces a pairing of bidegrees. Concrete filtered
pivots carry additional information. For example, the synthetic table
`[(0,0),(0,2),(1,2),(1,4),(2,4)]` admits both survivor zero and survivor
two. Lean checks the two explicit pairings. A second synthetic table
with unit Euler polynomial triggers the cutoff at level zero. The
combined checker rejects the unknot and positive trefoil. The ordinary
cutoff excludes level zero on both trefoils.

Lean checked singleton lists `[0]`, `[2]`, and `[-2]` on the unknot,
positive trefoil, and negative trefoil. Lean evaluation gives `[0]` on
the figure-eight braid `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹`. The figure-eight kernel
decision reached the time cap, so its result is recorded as evaluation.

The principal declarations use only `propext`, `Classical.choice`, and
`Quot.sound`. Build and replay the proof and run the small examples
with Lean 4.36.0 using these commands.

```sh
lake build +Proofs.BarNatanHomologicalCutoff:olean Challenge
lake env leanchecker Proofs.BarNatanHomologicalCutoff
lake env lean scripts/kh-homological-cutoff.lean
```

The checkout's Lake build reached the time cap while rebuilding
dependencies. Direct Lean compilation with the checked dependency
artifacts, kernel replay of the rebuilt cutoff module, and the
verification script then passed.

The proof module states the counterexample existential directly so that
the default `lake check` export omits the placeholder `Challenge.goal`.
The [verification script](../scripts/kh-homological-cutoff.lean)
establishes the exact named target.

```lean
import Challenge
import Proofs.BarNatanHomologicalCutoff

open Jones Jones.Khovanov.Reduction

example {b : Braid} (accepted : checkJonesCounterexampleByCutoff b = true) :
    Challenge.HasCounterexample :=
  exists_counterexample_of_checkJonesCounterexampleByCutoff accepted
```
