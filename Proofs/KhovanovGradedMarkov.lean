import Proofs.KhovanovCyclingGradedHomology
import Proofs.KhovanovReidemeisterThreeComparison
import Proofs.KhovanovStabilizationMonomial

/-! Ordinary inverse cancellation suffices for full
Markov invariance of the ordinary reduced Khovanov degree table. -/

namespace Jones.Khovanov.Reduction

/-- The local ordinary Khovanov comparison for inverse cancellation. -/
def InverseCancellationPreservesDegrees : Prop :=
  ∀ {n : Nat} (i : Fin n) (s : Sign) (w : BraidWord n),
    (homologyDegrees ⟨n, ⟨i, s⟩ :: ⟨i, s.flip⟩ :: w⟩).Perm (homologyDegrees ⟨n, w⟩)

private theorem homologyDegrees_artin_append (cancel : InverseCancellationPreservesDegrees)
    {n : Nat} {u v : BraidWord n} (move : BraidStep u v) (tail : BraidWord n) :
    (homologyDegrees ⟨n, u ++ tail⟩).Perm (homologyDegrees ⟨n, v ++ tail⟩) := by
  induction move generalizing tail with
  | cancel i s => exact cancel i s tail
  | commute i j separated => exact homologyDegrees_commute_front ⟨i, .positive⟩ ⟨j, .positive⟩ tail separated
  | braid i j adjacent => exact homologyDegrees_braid_front (w := tail) adjacent
  | @context front back a b _ ih =>
    have first := homologyDegrees_cycle front (a ++ (back ++ tail))
    have last := (homologyDegrees_cycle front (b ++ (back ++ tail))).symm
    have middle : (homologyDegrees ⟨n, (a ++ (back ++ tail)) ++ front⟩).Perm
        (homologyDegrees ⟨n, (b ++ (back ++ tail)) ++ front⟩) := by
      simpa only [List.append_assoc] using ih (back ++ tail ++ front)
    simpa only [List.append_assoc] using first.trans (middle.trans last)

/-- Inverse cancellation implies invariance of the entire degree table
under the Markov relation of the challenge. -/
theorem homologyDegrees_markov (cancel : InverseCancellationPreservesDegrees)
    {b c : Braid} (move : MarkovEquivalent b c) : (homologyDegrees b).Perm (homologyDegrees c) := by
  induction move with
  | step move =>
    cases move with
    | artin step => simpa only [List.append_nil] using homologyDegrees_artin_append cancel step []
    | cycle front back => exact homologyDegrees_cycle front back
    | stabilize w s => exact homologyDegrees_stabilize w s
  | refl => exact List.Perm.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

/-- The single reduced homology generator of the unknot has bidegree zero. -/
theorem homologyDegrees_unknot : homologyDegrees unknot = [(0, 0)] := by
  decide +kernel

/-- Once all local moves are compared, ordinary reduced rank different
from one certifies nontriviality. -/
theorem not_isUnknot_of_homology_rank (cancel : InverseCancellationPreservesDegrees) {b : Braid}
    (rank : (homologyDegrees b).length ≠ 1) : ¬ IsUnknot b := by
  intro equivalent
  have size := (homologyDegrees_markov cancel equivalent).length_eq
  rw [homologyDegrees_unknot] at size
  exact rank size

end Jones.Khovanov.Reduction
