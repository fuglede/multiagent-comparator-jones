import Proofs.KhovanovCyclingGradedHomology
import Proofs.KhovanovReidemeisterThreeComparison
import Proofs.KhovanovStabilizationMonomial
import Proofs.KhovanovInverseCancellationComparison
import Proofs.ExactJonesEvaluator

/-! Markov invariance of the ordinary reduced Khovanov degree table. -/

namespace Jones.Khovanov.Reduction

private theorem homologyDegrees_artin_append {n : Nat} {u v : BraidWord n}
    (move : BraidStep u v) (tail : BraidWord n) :
    (homologyDegrees ⟨n, u ++ tail⟩).Perm (homologyDegrees ⟨n, v ++ tail⟩) := by
  induction move generalizing tail with
  | cancel i s => exact BarNatanReidemeisterTwo.homologyDegrees_cancel_front i s tail
  | commute i j separated => exact homologyDegrees_commute_front ⟨i, .positive⟩ ⟨j, .positive⟩ tail separated
  | braid i j adjacent => exact homologyDegrees_braid_front (w := tail) adjacent
  | @context front back a b _ ih =>
    have first := homologyDegrees_cycle front (a ++ (back ++ tail))
    have last := (homologyDegrees_cycle front (b ++ (back ++ tail))).symm
    have middle : (homologyDegrees ⟨n, (a ++ (back ++ tail)) ++ front⟩).Perm
        (homologyDegrees ⟨n, (b ++ (back ++ tail)) ++ front⟩) := by
      simpa only [List.append_assoc] using ih (back ++ tail ++ front)
    simpa only [List.append_assoc] using first.trans (middle.trans last)

/-- The Markov relation preserves the entire ordinary reduced degree table. -/
theorem homologyDegrees_markov {b c : Braid} (move : MarkovEquivalent b c) :
    (homologyDegrees b).Perm (homologyDegrees c) := by
  induction move with
  | step move =>
    cases move with
    | artin step => simpa only [List.append_nil] using homologyDegrees_artin_append step []
    | cycle front back => exact homologyDegrees_cycle front back
    | stabilize w s => exact homologyDegrees_stabilize w s
  | refl => exact List.Perm.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

/-- The single reduced homology generator of the unknot has bidegree zero. -/
theorem homologyDegrees_unknot : homologyDegrees unknot = [(0, 0)] := by
  decide +kernel

/-- Ordinary reduced rank different from one certifies nontriviality. -/
theorem not_isUnknot_of_homology_rank {b : Braid}
    (rank : (homologyDegrees b).length ≠ 1) : ¬ IsUnknot b := by
  intro equivalent
  have size := (homologyDegrees_markov equivalent).length_eq
  rw [homologyDegrees_unknot] at size
  exact rank size

/-- Check an exact ordinary homology rank obstruction. -/
def homologyRankNontrivial (b : Braid) : Bool := (homologyDegrees b).length != 1

theorem homologyRankNontrivial_sound {b : Braid} (accepts : homologyRankNontrivial b = true) : ¬ IsUnknot b :=
  not_isUnknot_of_homology_rank (bne_iff_ne.mp accepts)

/-- Check knot status, unit Jones coefficients, and the rank obstruction. -/
def homologyRankCounterexample (b : Braid) : Bool :=
  (componentCount (b.word.map fun c => (c.index, Routing.crossed)) == 1) &&
    (ExactEvaluator.referencePolynomial b == [(0, 1)]) && homologyRankNontrivial b

theorem homologyRankCounterexample_sound {b : Braid} (accepts : homologyRankCounterexample b = true) :
    IsKnot b ∧ jonesCoefficient b = oneCoefficient ∧ ¬ IsUnknot b := by
  obtain ⟨⟨knot, polynomial⟩, rank⟩ := by
    simpa only [homologyRankCounterexample, Bool.and_eq_true, beq_iff_eq] using accepts
  refine ⟨knot, ?_, homologyRankNontrivial_sound rank⟩
  funext e
  rw [← ExactEvaluator.referencePolynomial_correct, polynomial]
  by_cases degree : e = 0
  · simp [degree, SparseLaurent.coefficient, oneCoefficient]
  · simp [degree, SparseLaurent.coefficient, oneCoefficient]

end Jones.Khovanov.Reduction
