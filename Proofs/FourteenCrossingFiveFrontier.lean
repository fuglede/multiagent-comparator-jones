import Proofs.FourteenCrossingSevenRemainingOrders
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier5522.Cover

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

private structure FiveFrontierCover where
  profile : List Nat
  detects : ∀ {r : List Nat} {w : BraidWord 4}, r ∈ ordersFor 4 profile →
    r ∉ registeredOrderExclusions 4 → w ∈ signedPackedCandidates 4 r (profileHints 4 profile r) →
    IsKnot ⟨4,w⟩ → jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩

private def fiveFrontierCover (profile : List Nat) (routes : List SymmetricCyclicRoute)
    (batch : routes ∈ fiveFrontierRoutes)
    (covered : ∀ {r : List Nat}, r ∈ ordersFor 4 profile →
      r ∉ routes.map SymmetricCyclicRoute.source → ∀ {w : BraidWord 4},
      w ∈ signedPackedCandidates 4 r (profileHints 4 profile r) →
      IsKnot ⟨4,w⟩ → jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩) : FiveFrontierCover :=
  ⟨profile, fun listed unlowered eligible =>
    covered listed (fun h => unlowered (fiveFrontierRouteExclusions_subset batch h)) eligible⟩

private def coveredFiveFrontier : List FiveFrontierCover := [
  fiveFrontierCover FiveFrontier3254.profile FiveFrontier3254.routes (by simp [fiveFrontierRoutes])
    FiveFrontier3254.covered,
  fiveFrontierCover FiveFrontier4334.profile FiveFrontier4334.routes (by simp [fiveFrontierRoutes])
    FiveFrontier4334.covered,
  fiveFrontierCover FiveFrontier2453.profile FiveFrontier2453.routes (by simp [fiveFrontierRoutes])
    FiveFrontier2453.covered,
  fiveFrontierCover FiveFrontier5243.profile FiveFrontier5243.routes (by simp [fiveFrontierRoutes])
    FiveFrontier5243.covered,
  fiveFrontierCover FiveFrontier3344.profile FiveFrontier3344.routes (by simp [fiveFrontierRoutes])
    FiveFrontier3344.covered,
  fiveFrontierCover FiveFrontier5423.profile FiveFrontier5423.routes (by simp [fiveFrontierRoutes])
    FiveFrontier5423.covered,
  fiveFrontierCover FiveFrontier2543.profile FiveFrontier2543.routes (by simp [fiveFrontierRoutes])
    FiveFrontier2543.covered,
  fiveFrontierCover FiveFrontier5333.profile FiveFrontier5333.routes (by simp [fiveFrontierRoutes])
    FiveFrontier5333.covered,
  fiveFrontierCover FiveFrontier5522.profile FiveFrontier5522.routes (by simp [fiveFrontierRoutes])
    FiveFrontier5522.covered
]

def coveredFiveFrontierProfiles : List (List Nat) := coveredFiveFrontier.map FiveFrontierCover.profile

def remainingFiveFrontierProfiles : List (List Nat) :=
  fiveFrontierProfiles.filter fun p => !coveredFiveFrontierProfiles.contains p

/-- A five-strand signing that remains after the checked reductions. -/
def InFiveStrandFrontier (w : BraidWord 4) : Prop :=
  ∃ p ∈ remainingFiveFrontierProfiles, ∃ r ∈ ordersFor 4 p,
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
    by_cases covered : p ∈ coveredFiveFrontierProfiles
    · obtain ⟨entry, _, rfl⟩ := List.mem_map.mp covered
      exact .inl (equiv.mpr (entry.detects order unlowered eligible wKnot wUnit))
    · have remaining : p ∈ remainingFiveFrontierProfiles :=
        List.mem_filter.mpr ⟨listed, by simpa using covered⟩
      exact .inr ⟨w,⟨p,remaining,r,order,unlowered,eligible,unresolved⟩,wKnot,wUnit,equiv⟩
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
