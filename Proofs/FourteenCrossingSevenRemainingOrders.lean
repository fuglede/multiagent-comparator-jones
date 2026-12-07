import Proofs.FourteenCrossingCertifiedCases
import Proofs.FourteenCrossingProfiles.Seven222242RemainingOrders
import Proofs.FourteenCrossingProfiles.Seven222332RemainingOrders
import Proofs.FourteenCrossingProfiles.Seven222422RemainingOrders
import Proofs.FourteenCrossingProfiles.Seven223232RemainingOrders
import Proofs.FourteenCrossingProfiles.Seven223322RemainingOrders
import Proofs.FourteenCrossingProfiles.Seven224222RemainingOrders
import Proofs.FourteenCrossingProfiles.Seven232232RemainingOrders
import Proofs.FourteenCrossingProfiles.Seven232322RemainingOrders
import Proofs.FourteenCrossingProfiles.Seven233222RemainingOrders
import Proofs.FourteenCrossingProfiles.Seven242222RemainingOrders
import Proofs.FourteenCrossingProfiles.Seven322232RemainingOrders
import Proofs.FourteenCrossingProfiles.Seven322322RemainingOrders
import Proofs.FourteenCrossingProfiles.Seven332222RemainingOrders

/-! The explicit seven-strand unsigned orders still requiring signing checks. -/

namespace Jones.FourteenCrossing.SevenFrontier

open ThirteenCrossing

private def profiles : List (List Nat) := [
  [3, 3, 2, 2, 2, 2],
  [3, 2, 2, 3, 2, 2],
  [3, 2, 2, 2, 3, 2],
  [2, 4, 2, 2, 2, 2],
  [2, 3, 3, 2, 2, 2],
  [2, 3, 2, 3, 2, 2],
  [2, 3, 2, 2, 3, 2],
  [2, 2, 4, 2, 2, 2],
  [2, 2, 3, 3, 2, 2],
  [2, 2, 3, 2, 3, 2],
  [2, 2, 2, 4, 2, 2],
  [2, 2, 2, 3, 3, 2],
  [2, 2, 2, 2, 4, 2]
]

private theorem profiles_eq :
    (TwelveCrossing.multiplicityProfiles 6 2).filter
      (fun p => !(certifiedProfilesAfterCyclicLowering 6).contains p) = profiles := by decide +kernel

def orders : List (List Nat) :=
  Seven332222.remainingOrders ++ Seven322322.remainingOrders ++ Seven322232.remainingOrders ++
  Seven242222.remainingOrders ++ Seven233222.remainingOrders ++ Seven232322.remainingOrders ++
  Seven232232.remainingOrders ++ Seven224222.remainingOrders ++ Seven223322.remainingOrders ++
  Seven223232.remainingOrders ++ Seven222422.remainingOrders ++ Seven222332.remainingOrders ++
  Seven222242.remainingOrders

private theorem orders_eq : profiles.flatMap (fun p =>
    (ordersFor 6 p).filter (fun r => !(registeredOrderExclusions 6).contains r)) = orders := by
  simp only [profiles, orders, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
    Seven222242.remainingOrders_eq, Seven222332.remainingOrders_eq,
    Seven222422.remainingOrders_eq, Seven223232.remainingOrders_eq,
    Seven223322.remainingOrders_eq, Seven224222.remainingOrders_eq,
    Seven232232.remainingOrders_eq, Seven232322.remainingOrders_eq,
    Seven233222.remainingOrders_eq, Seven242222.remainingOrders_eq,
    Seven322232.remainingOrders_eq, Seven322322.remainingOrders_eq,
    Seven332222.remainingOrders_eq]

theorem mem_orders {p r : List Nat} (profile : p ∈ TwelveCrossing.multiplicityProfiles 6 2)
    (uncertified : p ∉ certifiedProfilesAfterCyclicLowering 6)
    (order : r ∈ ordersFor 6 p) (least : r ∉ registeredOrderExclusions 6) : r ∈ orders := by
  rw [← orders_eq, ← profiles_eq]
  exact List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨profile, by simpa using uncertified⟩,
    List.mem_filter.mpr ⟨order, by simpa using least⟩⟩

/-- The remaining orders after applying the complete signed order covers. -/
def uncertifiedOrders : List (List Nat) := orders.filter fun r => !(certifiedOrders 6).contains r

theorem mem_uncertifiedOrders {p r : List Nat} (profile : p ∈ TwelveCrossing.multiplicityProfiles 6 2)
    (uncertified : p ∉ certifiedProfilesAfterCyclicLowering 6) (order : r ∈ ordersFor 6 p)
    (least : r ∉ registeredOrderExclusions 6) (unsigned : r ∉ certifiedOrders 6) :
    r ∈ uncertifiedOrders :=
  List.mem_filter.mpr ⟨mem_orders profile uncertified order least, by simpa using unsigned⟩

/-- The last retained order of this profile has a complete signed cover. -/
theorem all_orders_covered222422 :
    ((ordersFor 6 [2,2,2,4,2,2]).filter (fun r => !(registeredOrderExclusions 6).contains r)).filter
      (fun r => !(certifiedOrders 6).contains r) = [] := by
  rw [Seven222422.remainingOrders_eq]
  decide +kernel

/-- All six retained orders of this profile have complete signed covers. -/
theorem all_orders_covered223322 :
    ((ordersFor 6 [2,2,3,3,2,2]).filter (fun r => !(registeredOrderExclusions 6).contains r)).filter
      (fun r => !(certifiedOrders 6).contains r) = [] := by
  rw [Seven223322.remainingOrders_eq]
  decide +kernel

/-- All retained orders of this profile have complete signed covers. -/
theorem all_orders_covered332222 :
    ((ordersFor 6 [3,3,2,2,2,2]).filter (fun r => !(registeredOrderExclusions 6).contains r)).filter
      (fun r => !(certifiedOrders 6).contains r) = [] := by
  rw [Seven332222.remainingOrders_eq]
  decide +kernel

/-- All retained orders of this profile have complete signed covers. -/
theorem all_orders_covered224222 :
    ((ordersFor 6 [2,2,4,2,2,2]).filter (fun r => !(registeredOrderExclusions 6).contains r)).filter
      (fun r => !(certifiedOrders 6).contains r) = [] := by
  rw [Seven224222.remainingOrders_eq]
  decide +kernel

/-- All retained orders of this profile have complete signed covers. -/
theorem all_orders_covered242222 :
    ((ordersFor 6 [2,4,2,2,2,2]).filter (fun r => !(registeredOrderExclusions 6).contains r)).filter
      (fun r => !(certifiedOrders 6).contains r) = [] := by
  rw [Seven242222.remainingOrders_eq]
  decide +kernel

/-- All retained orders of this profile have complete signed covers. -/
theorem all_orders_covered233222 :
    ((ordersFor 6 [2,3,3,2,2,2]).filter (fun r => !(registeredOrderExclusions 6).contains r)).filter
      (fun r => !(certifiedOrders 6).contains r) = [] := by
  rw [Seven233222.remainingOrders_eq]
  decide +kernel

/-- All retained orders of this profile have complete signed covers. -/
theorem all_orders_covered232322 :
    ((ordersFor 6 [2,3,2,3,2,2]).filter (fun r => !(registeredOrderExclusions 6).contains r)).filter
      (fun r => !(certifiedOrders 6).contains r) = [] := by
  rw [Seven232322.remainingOrders_eq]
  decide +kernel

end Jones.FourteenCrossing.SevenFrontier

namespace Jones.FourteenCrossing

open AdjacentProjection ThirteenCrossing

/-- The remaining five-strand profiles have multiplicities at most five.
The seven-strand case uses an explicit list of unsigned orders. -/
theorem reduce_to_five_or_seven_frontier (b : Braid) (length : b.word.length ≤ 14)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨
    (∃ p ∈ TwelveCrossing.multiplicityProfiles 4 6, p ∉ certifiedProfilesAfterCyclicLowering 4 ∧
      (∀ m ∈ p, m ≤ 5) ∧ ∃ r ∈ ordersFor 4 p, r ∉ registeredOrderExclusions 4 ∧
      ∃ w ∈ signedPackedCandidates 4 r (profileHints 4 p r), (⟨4,w⟩ : Braid) ∉ certifiedSignings ∧
      IsKnot ⟨4,w⟩ ∧ jonesCoefficient ⟨4,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨4,w⟩)) ∨
    (∃ r ∈ SevenFrontier.orders, ∃ w ∈ signedPackedCandidates 6 r (loweringHints (decodeIndices 6 r)),
      IsKnot ⟨6,w⟩ ∧ jonesCoefficient ⟨6,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨6,w⟩)) := by
  rcases reduce_to_unresolved_orders_after_symmetry_lowering b length knot unit with done |
    ⟨n,width,p,profile,uncovered,r,order,unlowered,_,w,eligible,unresolved,wKnot,wUnit,equiv⟩
  · exact .inl done
  rcases width with rfl | rfl
  · have profile' : p ∈ TwelveCrossing.multiplicityProfiles 4 6 := profile
    exact .inr (.inl ⟨p,profile',uncovered,fun _ listed =>
      multiplicity_le_five_of_uncertified_profile profile' uncovered listed,
      r,order,unlowered,w,eligible,unresolved,wKnot,wUnit,equiv⟩)
  · exact .inr (.inr ⟨r,SevenFrontier.mem_orders profile uncovered order unlowered,
      w,eligible,wKnot,wUnit,equiv⟩)

end Jones.FourteenCrossing
