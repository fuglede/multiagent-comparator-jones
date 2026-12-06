import Proofs.ThirteenCrossingHintedProfiles.Profile33232Pending
import Proofs.MatchingLaurentEvaluation
import Proofs.MatchingTable6

namespace Jones.ThirteenCrossing.HintedProfiles

open BoundaryMatchingTransfer

private theorem close_positive (m : Fin 132) : 0 < Strands6.model.closes m := by
  have checked : ((List.finRange 132).all fun state =>
      decide (0 < Strands6.model.closes state)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked m (List.mem_finRange m))

def checksRepresentative33232 (w : BraidWord 5) : Bool :=
  w.length == 13 && ClosurePermutation.cycleCount (w.map Crossing.index) == 1 &&
    matchingUnitTest Strands6.model w

theorem checksRepresentative33232_sound (w : BraidWord 5) (passed : checksRepresentative33232 w = true) :
    w.length = 13 ∧ IsKnot ⟨5,w⟩ ∧ jonesCoefficient ⟨5,w⟩ = oneCoefficient := by
  simp only [checksRepresentative33232, Bool.and_eq_true, beq_iff_eq] at passed
  obtain ⟨⟨length,cycles⟩,unit⟩ := passed
  refine ⟨length,(CoxeterBraid.isKnot_iff_closureCount _).mpr ?_,?_⟩
  · rw [CoxeterBraid.closureCount_eq_cycleCount]
    exact cycles
  · exact (matchingUnitTest_eq_true_iff Strands6.model Strands6.vertical close_positive w).mp unit

end Jones.ThirteenCrossing.HintedProfiles
