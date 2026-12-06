import Proofs.FourteenCrossingFiveLongProfiles
import Proofs.FourteenCrossingProfiles.Five4325OrderCover
import Proofs.FourteenCrossingProfiles.Five5225OrderCover
import Proofs.FourteenCrossingProfiles.Five6224OrderCover
import Proofs.FourteenCrossingProfiles.Five6242OrderCover
import Proofs.FourteenCrossingProfiles.Five7232OrderCover
import Proofs.FourteenCrossingProfiles.Five7322OrderCover
import Proofs.FourteenCrossingProfiles.Seven322223Cover
import Proofs.FourteenCrossingProfiles.Seven323222Cover
import Proofs.FourteenCrossingProfiles.Seven422222ProfileCover
import Proofs.FourteenCrossingProfiles.SevenEmptyProfiles

/-! Remove verified profiles and individual signings from the fourteen-crossing problem. -/

namespace Jones.FourteenCrossing

open AdjacentProjection ThirteenCrossing

private def emptyFiveProfiles : List (List Nat) :=
  (TwelveCrossing.multiplicityProfiles 4 6).filter fun p => !reflectionProfilePass 4 p

private theorem noOrders4226 : ordersFor 4 [4,2,2,6] = [] := by
  rw [ordersFor_eq_reflectedSeeds 4 2 [4,2,2,6] (by decide) (by decide)]
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem noOrders3236 : ordersFor 4 [3,2,3,6] = [] := by
  rw [ordersFor_eq_reflectedSeeds 4 2 [3,2,3,6] (by decide) (by decide)]
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem noOrders3524 : ordersFor 4 [3,5,2,4] = [] := by
  rw [ordersFor_eq_reflectedSeeds 4 2 [3,5,2,4] (by decide) (by decide)]
  decide +kernel

def certifiedProfiles (n : Nat) : List (List Nat) :=
  if n = 4 then
    [[8,2,2,2], [7,2,2,3], [7,2,3,2], [7,3,2,2], [6,2,4,2], [6,2,2,4], [4,2,2,6],
      [4,3,2,5], [5,2,2,5], [3,2,3,6], [3,5,2,4]] ++ emptyFiveProfiles
  else if n = 6 then
    [4,2,2,2,2,2] :: [3,2,2,2,2,3] :: [3,2,3,2,2,2] :: emptySevenProfiles
  else []

def profileHints (n : Nat) (p r : List Nat) : List LoweringHint :=
  if n = 4 ∧ p = [7,2,2,3] then hints7223 r
  else if n = 4 ∧ p = [4,3,2,5] then Five4325.hints r
  else if n = 4 ∧ p = [5,2,2,5] then Five5225.hints r
  else if n = 4 ∧ p = [7,3,2,2] then Five7322.hints r
  else if n = 4 ∧ p = [6,2,4,2] then Five6242.hints r
  else if n = 4 ∧ (p = [8,2,2,2] ∨ p = [7,2,3,2]) then []
  else loweringHints (decodeIndices n r)

theorem profileHints_checked (n : Nat) (p r : List Nat) :
    (profileHints n p r).all (checkLoweringHint (decodeIndices n r)) = true := by
  unfold profileHints
  split
  · rename_i selected
    rw [selected.1]
    exact hints7223_checked r
  · split
    · rename_i selected
      rw [selected.1]
      exact Five4325.hints_checked r
    · split
      · rename_i selected
        rw [selected.1]
        exact Five5225.hints_checked r
      · split
        · rename_i selected
          rw [selected.1]
          exact Five7322.hints_checked r
        · split
          · rename_i selected
            rw [selected.1]
            exact Five6242.hints_checked r
          · split
            · rfl
            · exact loweringHints_checked _

theorem certifiedProfiles_sound (n : Nat) (p : List Nat) (listed : p ∈ certifiedProfiles n) :
    PackedOrdersCovered n (ordersFor n p) (profileHints n p) := by
  by_cases width : n = 4
  · subst n
    change p ∈ [[8,2,2,2], [7,2,2,3], [7,2,3,2], [7,3,2,2], [6,2,4,2], [6,2,2,4], [4,2,2,6],
      [4,3,2,5], [5,2,2,5], [3,2,3,6], [3,5,2,4]] ++ emptyFiveProfiles at listed
    rcases List.mem_append.mp listed with covered | empty
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at covered
      rcases covered with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · intro r hr
        simpa [profileHints] using covered8222 r hr
      · intro r hr
        simpa [profileHints] using covered7223 r hr
      · intro r hr
        simpa [profileHints] using Five7232.covered r hr
      · intro r hr
        simpa [profileHints] using Five7322.covered r hr
      · intro r hr
        simpa [profileHints] using Five6242.covered r hr
      · intro r hr
        simpa [profileHints,Five6224.hints] using Five6224.covered r hr
      · intro r hr
        simp [noOrders4226] at hr
      · intro r hr
        simpa [profileHints] using Five4325.covered r hr
      · intro r hr
        simpa [profileHints] using Five5225.covered r hr
      · intro r hr
        simp [noOrders3236] at hr
      · intro r hr
        simp [noOrders3524] at hr
    · have failed : reflectionProfilePass 4 p = false := by
        simpa using (List.mem_filter.mp empty).2
      intro r hr
      simp [ordersFor_eq_nil_of_reflectionProfile 4 p failed] at hr
  · by_cases seven : n = 6
    · subst n
      change p ∈ [4,2,2,2,2,2] :: [3,2,2,2,2,3] :: [3,2,3,2,2,2] :: emptySevenProfiles at listed
      simp only [List.mem_cons] at listed
      rcases listed with rfl | rfl | rfl | empty
      · exact Seven422222.covered _
      · exact Seven322223.covered _
      · exact Seven323222.covered _
      · exact coveredEmptySeven p empty _
    · simp [certifiedProfiles,width,seven] at listed

def certifiedSignings : List Braid :=
  Seven422222Signings.signings.map fun w => ⟨6,w⟩

theorem certifiedSignings_sound (b : Braid) (listed : b ∈ certifiedSignings)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  obtain ⟨w,member,rfl⟩ := List.mem_map.mp listed
  exact Seven422222Signings.detects w member knot unit

/-- Restrict either fourteen-crossing width to the unchecked signed cases. -/
theorem reduce_to_unresolved_signings (b : Braid) (length : b.word.length ≤ 14)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 4 ∨ n = 6) ∧
      ∃ p ∈ TwelveCrossing.multiplicityProfiles n (14-2*n), p ∉ certifiedProfiles n ∧
      ∃ r ∈ ordersFor n p, ∃ w ∈ signedPackedCandidates n r (profileHints n p r),
        (⟨n,w⟩ : Braid) ∉ certifiedSignings ∧ IsKnot ⟨n,w⟩ ∧
        jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) := by
  rcases reduce_to_uncovered_profiles certifiedProfiles profileHints
      (fun n _ p _ r _ => profileHints_checked n p r) certifiedProfiles_sound b length knot unit with done |
    ⟨n,width,p,profile,uncovered,r,listed,w,eligible,wKnot,wUnit,equiv⟩
  · exact .inl done
  · by_cases verified : (⟨n,w⟩ : Braid) ∈ certifiedSignings
    · exact .inl (equiv.mpr (certifiedSignings_sound _ verified wKnot wUnit))
    · exact .inr ⟨n,width,p,profile,uncovered,r,listed,w,eligible,verified,wKnot,wUnit,equiv⟩

/-- Unsigned orders whose entire packed covers have been certified. -/
def certifiedOrders (n : Nat) : List (List Nat) :=
  if n = 6 then [Seven422222Order.order,Seven322223.third] else []

/-- Restrict either fourteen-crossing width to the unchecked profiles and orders. -/
theorem reduce_to_unresolved_orders (b : Braid) (length : b.word.length ≤ 14)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 4 ∨ n = 6) ∧
      ∃ p ∈ TwelveCrossing.multiplicityProfiles n (14-2*n), p ∉ certifiedProfiles n ∧
      ∃ r ∈ ordersFor n p, r ∉ certifiedOrders n ∧
      ∃ w ∈ signedPackedCandidates n r (profileHints n p r),
        (⟨n,w⟩ : Braid) ∉ certifiedSignings ∧ IsKnot ⟨n,w⟩ ∧
        jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) := by
  rcases reduce_to_unresolved_signings b length knot unit with done |
    ⟨n,width,p,profile,uncovered,r,listed,w,eligible,unverified,wKnot,wUnit,equiv⟩
  · exact .inl done
  · by_cases verified : r ∈ certifiedOrders n
    · rcases width with rfl | rfl
      · simp [certifiedOrders] at verified
      · have options : r = Seven422222Order.order ∨ r = Seven322223.third := by
          simpa [certifiedOrders] using verified
        rcases options with rfl | rfl
        · exact .inl (equiv.mpr (Seven422222Order.detects eligible wKnot wUnit))
        · exact .inl (equiv.mpr (Seven322223.Third.detects eligible wKnot wUnit))
    · exact .inr ⟨n,width,p,profile,uncovered,r,listed,verified,w,eligible,unverified,wKnot,wUnit,equiv⟩

end Jones.FourteenCrossing
