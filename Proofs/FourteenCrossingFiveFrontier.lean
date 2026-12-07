import Proofs.FourteenCrossingFiveFrontierProfiles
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
import Proofs.FourteenCrossingProfiles.FiveFrontier5342.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier5432.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier4352.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier4343.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier3533.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier2552.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Cover
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Cover

/-! The fourteen-crossing reduction after closing the seven-strand frontier. -/

namespace Jones.FourteenCrossing

open AdjacentProjection ThirteenCrossing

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
    FiveFrontier5522.covered,
  fiveFrontierCover FiveFrontier5342.profile FiveFrontier5342.routes (by simp [fiveFrontierRoutes])
    FiveFrontier5342.covered,
  fiveFrontierCover FiveFrontier5432.profile FiveFrontier5432.routes (by simp [fiveFrontierRoutes])
    FiveFrontier5432.covered,
  fiveFrontierCover FiveFrontier4253.profile FiveFrontier4253.routes (by simp [fiveFrontierRoutes])
    FiveFrontier4253.covered,
  fiveFrontierCover FiveFrontier4352.profile FiveFrontier4352.routes (by simp [fiveFrontierRoutes])
    FiveFrontier4352.covered,
  fiveFrontierCover FiveFrontier4343.profile FiveFrontier4343.routes (by simp [fiveFrontierRoutes])
    FiveFrontier4343.covered,
  fiveFrontierCover FiveFrontier4532.profile FiveFrontier4532.routes (by simp [fiveFrontierRoutes])
    FiveFrontier4532.covered,
  fiveFrontierCover FiveFrontier3533.profile FiveFrontier3533.routes (by simp [fiveFrontierRoutes])
    FiveFrontier3533.covered,
  fiveFrontierCover FiveFrontier4433.profile FiveFrontier4433.routes (by simp [fiveFrontierRoutes])
    FiveFrontier4433.covered,
  fiveFrontierCover FiveFrontier4442.profile FiveFrontier4442.routes (by simp [fiveFrontierRoutes])
    FiveFrontier4442.covered,
  fiveFrontierCover FiveFrontier2552.profile FiveFrontier2552.routes (by simp [fiveFrontierRoutes])
    FiveFrontier2552.covered,
  fiveFrontierCover FiveFrontier3353.profile FiveFrontier3353.routes (by simp [fiveFrontierRoutes])
    FiveFrontier3353.covered,
  fiveFrontierCover FiveFrontier3443.profile FiveFrontier3443.routes (by simp [fiveFrontierRoutes])
    FiveFrontier3443.covered,
  fiveFrontierCover FiveFrontier3452.profile FiveFrontier3452.routes (by simp [fiveFrontierRoutes])
    FiveFrontier3452.covered,
  fiveFrontierCover FiveFrontier3542.profile FiveFrontier3542.routes (by simp [fiveFrontierRoutes])
    FiveFrontier3542.covered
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
