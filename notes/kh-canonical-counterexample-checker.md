# Certified canonical degree evaluation

The evaluator builds the reduced monomial Bar–Natan matrix directly
from its local edge coefficients. It uses the existing finite reducer's
cached rank-one update at each pivot. The pivot search picks a nonzero
entry of least quantum increase. Homological degree is passed to the
matrix reducer, and quantum degree determines the minimum pivot.

The correctness proof uses each minimum to certify that the current
differential raises filtration by at least that pivot's quantum
increase. The retract and inclusion therefore preserve every
filtration cutoff. At termination a knot has a single surviving
basis element, and its quantum degree is the threshold of the
canonical nonzero homology class.

The counterexample checker first verifies knot closure and the exact
unit Jones coefficient condition. A nonzero computed degree rules out
Markov equivalence with the unknot, which has canonical degree zero.
Knot closure, the Jones coefficient function, and the canonical degree
are preserved by Markov equivalence. The combined check therefore
has the same answer on every representative.
[Lean evaluator](../Proofs/BarNatanCanonicalEvaluator.lean).

Lean 4.36 compiled the evaluator and `leanchecker` replayed it. The
axiom audit found only `propext`, `Classical.choice`, and `Quot.sound`.
The four bounded examples compute degrees `0`, `2`, `-2`, and `0` for
the unknot, positive and negative trefoils, and figure-eight knot.
Each returns false from the combined counterexample checker.

Build and replay the proof with the repository's pinned Lean toolchain.

```sh
lake build Proofs.BarNatanCanonicalEvaluator
lake env leanchecker Proofs.BarNatanCanonicalEvaluator
```

Run the examples by saving the following as a Lean file in the
worktree and passing it to `lake env lean`.

```lean
import Proofs.BarNatanCanonicalEvaluator

open Jones Jones.Khovanov.Reduction

def positiveTrefoil : Braid := ⟨1, List.replicate 3 ⟨0, .positive⟩⟩
def negativeTrefoil : Braid := ⟨1, List.replicate 3 ⟨0, .negative⟩⟩
def figureEight : Braid :=
  ⟨2, [⟨0, .positive⟩, ⟨1, .negative⟩, ⟨0, .positive⟩, ⟨1, .negative⟩]⟩

#eval computeCanonicalLevel unknot
#eval computeCanonicalLevel positiveTrefoil
#eval computeCanonicalLevel negativeTrefoil
#eval computeCanonicalLevel figureEight

#eval [unknot, positiveTrefoil, negativeTrefoil, figureEight].map checkCanonicalCounterexample
```
