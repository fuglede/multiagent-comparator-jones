import Proofs.FourteenCrossingSevenRemainingOrders

/-! The fourteen-crossing reduction after closing the seven-strand frontier. -/

namespace Jones.FourteenCrossing

open AdjacentProjection ThirteenCrossing

/-- Five-strand profiles left by the checked cyclic and signed covers. -/
def fiveFrontierProfiles : List (List Nat) := [
  [5,5,2,2], [5,4,3,2], [5,4,2,3], [5,3,4,2], [5,3,3,3], [5,2,4,3],
  [4,5,3,2], [4,4,4,2], [4,4,3,3], [4,3,5,2], [4,3,4,3], [4,3,3,4], [4,2,5,3],
  [3,5,4,2], [3,5,3,3], [3,4,5,2], [3,4,4,3], [3,3,5,3], [3,3,4,4], [3,2,5,4],
  [2,5,5,2], [2,5,4,3], [2,4,5,3]
]

theorem fiveFrontierProfiles_eq :
    (TwelveCrossing.multiplicityProfiles 4 6).filter
      (fun p => !(certifiedProfilesAfterCyclicLowering 4).contains p) = fiveFrontierProfiles := by
  calc
    _ = (TwelveCrossing.multiplicityProfiles 4 6).filter (fun p => !fiveProfileCovered p) := by
      apply List.filter_congr
      intro p listed
      apply congrArg Bool.not
      exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans (fiveProfileCovered_iff listed).symm)
    _ = fiveFrontierProfiles := by decide +kernel

theorem SevenFrontier.all_orders_covered : SevenFrontier.uncertifiedOrders = [] := by
  decide +kernel

/-- A five-strand signing that remains after the checked reductions. -/
def InFiveStrandFrontier (w : BraidWord 4) : Prop :=
  ∃ p ∈ fiveFrontierProfiles, ∃ r ∈ ordersFor 4 p,
    r ∉ registeredOrderExclusions 4 ∧
    w ∈ signedPackedCandidates 4 r (profileHints 4 p r) ∧
    (⟨4,w⟩ : Braid) ∉ certifiedSignings

/-- Every unresolved case through fourteen crossings has a five-strand representative
in one of the explicit remaining profiles. -/
theorem reduce_to_five_frontier (b : Braid) (length : b.word.length ≤ 14)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ w : BraidWord 4, InFiveStrandFrontier w ∧ IsKnot ⟨4,w⟩ ∧
      jonesCoefficient ⟨4,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨4,w⟩) := by
  rcases reduce_to_unresolved_orders_after_symmetry_lowering b length knot unit with done |
    ⟨n,width,p,profile,uncovered,r,order,unlowered,uncoveredOrder,w,eligible,unresolved,wKnot,wUnit,equiv⟩
  · exact .inl done
  rcases width with rfl | rfl
  · have listed : p ∈ fiveFrontierProfiles := by
      rw [← fiveFrontierProfiles_eq]
      exact List.mem_filter.mpr ⟨profile, by simpa using uncovered⟩
    exact .inr ⟨w,⟨p,listed,r,order,unlowered,eligible,unresolved⟩,wKnot,wUnit,equiv⟩
  · have impossible := SevenFrontier.mem_uncertifiedOrders profile uncovered order unlowered uncoveredOrder
    rw [SevenFrontier.all_orders_covered] at impossible
    exact False.elim (List.not_mem_nil impossible)

/-- Detection on the remaining five-strand signings suffices through fourteen crossings. -/
theorem detects_through_fourteen_of_five_frontier
    (detects : ∀ w : BraidWord 4, InFiveStrandFrontier w → IsKnot ⟨4,w⟩ →
      jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩)
    (b : Braid) (length : b.word.length ≤ 14) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  rcases reduce_to_five_frontier b length knot unit with done | ⟨w,listed,wKnot,wUnit,equiv⟩
  · exact done
  · exact equiv.mpr (detects w listed wKnot wUnit)

end Jones.FourteenCrossing
