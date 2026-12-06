import Proofs.FourteenCrossingCoveredSevenOrders
import Proofs.FourteenCrossingSevenAdditionalSignings
import Proofs.FourteenCrossingRegisteredOrderExclusions
import Proofs.FourteenCrossingFiveBandCases
import Proofs.FourteenCrossingFiveLongProfiles
import Proofs.FourteenCrossingProfiles.Five2255EmptyCover
import Proofs.FourteenCrossingProfiles.Five2264EmptyCover
import Proofs.FourteenCrossingProfiles.Five2273OrderCover
import Proofs.FourteenCrossingProfiles.Five2282OrderCover
import Proofs.FourteenCrossingProfiles.Five2354EmptyCover
import Proofs.FourteenCrossingProfiles.Five2363OrderCover
import Proofs.FourteenCrossingProfiles.Five2372OrderCover
import Proofs.FourteenCrossingProfiles.Five2444EmptyCover
import Proofs.FourteenCrossingProfiles.Five2462OrderCover
import Proofs.FourteenCrossingProfiles.Five2633OrderCover
import Proofs.FourteenCrossingProfiles.Five2642OrderCover
import Proofs.FourteenCrossingProfiles.Five2732OrderCover
import Proofs.FourteenCrossingProfiles.Five2822OrderCover
import Proofs.FourteenCrossingProfiles.Five3245OrderCover
import Proofs.FourteenCrossingProfiles.Five3263OrderCover
import Proofs.FourteenCrossingProfiles.Five3272OrderCover
import Proofs.FourteenCrossingProfiles.Five3335EmptyCover
import Proofs.FourteenCrossingProfiles.Five3362OrderCover
import Proofs.FourteenCrossingProfiles.Five3434OrderCover
import Proofs.FourteenCrossingProfiles.Five3623OrderCover
import Proofs.FourteenCrossingProfiles.Five3632OrderCover
import Proofs.FourteenCrossingProfiles.Five3722OrderCover
import Proofs.FourteenCrossingProfiles.Five4235OrderCover
import Proofs.FourteenCrossingProfiles.Five4244OrderCover
import Proofs.FourteenCrossingProfiles.Five4262OrderCover
import Proofs.FourteenCrossingProfiles.Five4325OrderCover
import Proofs.FourteenCrossingProfiles.Five4424OrderCover
import Proofs.FourteenCrossingProfiles.Five4523OrderCover
import Proofs.FourteenCrossingProfiles.Five4622OrderCover
import Proofs.FourteenCrossingProfiles.Five5225OrderCover
import Proofs.FourteenCrossingProfiles.Five5234OrderCover
import Proofs.FourteenCrossingProfiles.Five5252OrderCover
import Proofs.FourteenCrossingProfiles.Five5324OrderCover
import Proofs.FourteenCrossingProfiles.Five6224OrderCover
import Proofs.FourteenCrossingProfiles.Five6233OrderCover
import Proofs.FourteenCrossingProfiles.Five6242OrderCover
import Proofs.FourteenCrossingProfiles.Five6323OrderCover
import Proofs.FourteenCrossingProfiles.Five6332OrderCover
import Proofs.FourteenCrossingProfiles.Five6422OrderCover
import Proofs.FourteenCrossingProfiles.Five7232OrderCover
import Proofs.FourteenCrossingProfiles.Five7322OrderCover
import Proofs.FourteenCrossingProfiles.Seven322223Cover
import Proofs.FourteenCrossingProfiles.Seven323222Cover
import Proofs.FourteenCrossingProfiles.Seven422222ProfileCover
import Proofs.FourteenCrossingProfiles.SevenEmptyProfiles

/-! Remove verified profiles and individual signings from the fourteen-crossing problem. -/

namespace Jones.FourteenCrossing

open AdjacentProjection ThirteenCrossing

private structure FiveProfileCertificate (profileOrders : List Nat → List (List Nat)) where
  profile : List Nat
  hints : List Nat → List LoweringHint
  hints_checked : ∀ r, (hints r).all (checkLoweringHint (decodeIndices 4 r)) = true
  covered : PackedOrdersCovered 4 (profileOrders profile) hints

private def defaultFiveHints (r : List Nat) : List LoweringHint := loweringHints (decodeIndices 4 r)

private def emptyFiveCase (p : List Nat) (empty : ordersFor 4 p = []) : FiveProfileCertificate (ordersFor 4) :=
  ⟨p,defaultFiveHints,fun r => loweringHints_checked (decodeIndices 4 r),by
    intro r listed
    simp [empty] at listed⟩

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

private def fiveCases : List (FiveProfileCertificate (ordersFor 4)) := [
  ⟨[8,2,2,2],fun _ => [],fun _ => rfl,covered8222⟩,
  ⟨[7,2,2,3],hints7223,hints7223_checked,covered7223⟩,
  ⟨[7,2,3,2],fun _ => [],fun _ => rfl,Five7232.covered⟩,
  ⟨[7,3,2,2],Five7322.hints,Five7322.hints_checked,Five7322.covered⟩,
  ⟨[6,2,4,2],Five6242.hints,Five6242.hints_checked,Five6242.covered⟩,
  ⟨[6,2,2,4],Five6224.hints,fun _ => loweringHints_checked _,Five6224.covered⟩,
  emptyFiveCase [4,2,2,6] noOrders4226,
  ⟨[4,3,2,5],Five4325.hints,Five4325.hints_checked,Five4325.covered⟩,
  ⟨[5,2,2,5],Five5225.hints,Five5225.hints_checked,Five5225.covered⟩,
  emptyFiveCase [3,2,3,6] noOrders3236,
  emptyFiveCase [3,5,2,4] noOrders3524,
  ⟨[3,2,4,5],Five3245.hints,Five3245.hints_checked,Five3245.covered⟩,
  ⟨[4,2,3,5],Five4235.hints,Five4235.hints_checked,Five4235.covered⟩,
  ⟨[4,4,2,4],Five4424.hints,Five4424.hints_checked,Five4424.covered⟩,
  ⟨[2,2,8,2],Five2282.hints,Five2282.hints_checked,Five2282.covered⟩,
  ⟨[2,6,3,3],Five2633.hints,Five2633.hints_checked,Five2633.covered⟩,
  ⟨[2,8,2,2],Five2822.hints,Five2822.hints_checked,Five2822.covered⟩,
  ⟨[3,4,3,4],Five3434.hints,Five3434.hints_checked,Five3434.covered⟩,
  ⟨[3,6,2,3],Five3623.hints,Five3623.hints_checked,Five3623.covered⟩,
  ⟨[6,2,3,3],Five6233.hints,Five6233.hints_checked,Five6233.covered⟩,
  ⟨[6,3,2,3],Five6323.hints,Five6323.hints_checked,Five6323.covered⟩,
  ⟨[3,7,2,2],Five3722.hints,Five3722.hints_checked,Five3722.covered⟩,
  ⟨[6,4,2,2],Five6422.hints,Five6422.hints_checked,Five6422.covered⟩,
  ⟨[4,2,4,4],Five4244.hints,Five4244.hints_checked,Five4244.covered⟩,
  ⟨[5,2,3,4],Five5234.hints,Five5234.hints_checked,Five5234.covered⟩,
  ⟨[5,2,5,2],Five5252.hints,Five5252.hints_checked,Five5252.covered⟩,
  ⟨[5,3,2,4],Five5324.hints,Five5324.hints_checked,Five5324.covered⟩,
  ⟨[6,3,3,2],Five6332.hints,Five6332.hints_checked,Five6332.covered⟩,
  ⟨[2,2,7,3],Five2273.hints,Five2273.hints_checked,Five2273.covered⟩,
  ⟨[2,3,7,2],Five2372.hints,Five2372.hints_checked,Five2372.covered⟩,
  ⟨[2,7,3,2],Five2732.hints,Five2732.hints_checked,Five2732.covered⟩,
  ⟨[4,5,2,3],Five4523.hints,Five4523.hints_checked,Five4523.covered⟩,
  ⟨[3,2,7,2],Five3272.hints,Five3272.hints_checked,Five3272.covered⟩,
  ⟨[2,3,6,3],Five2363.hints,Five2363.hints_checked,Five2363.covered⟩,
  ⟨[4,2,6,2],Five4262.hints,Five4262.hints_checked,Five4262.covered⟩,
  ⟨[4,6,2,2],Five4622.hints,Five4622.hints_checked,Five4622.covered⟩,
  emptyFiveCase [2,2,5,5] Five2255.orders_eq_nil,
  emptyFiveCase [2,2,6,4] Five2264.orders_eq_nil,
  emptyFiveCase [2,3,5,4] Five2354.orders_eq_nil,
  emptyFiveCase [2,4,4,4] Five2444.orders_eq_nil,
  emptyFiveCase [3,3,3,5] Five3335.orders_eq_nil
]

private def findFiveCase (p : List Nat) : Option (FiveProfileCertificate (ordersFor 4)) :=
  fiveCases.find? (fun row => row.profile == p)

/-- Orders with no registered cyclic lowering. -/
def ordersAfterCyclicLowering (n : Nat) (p : List Nat) : List (List Nat) :=
  (ordersFor n p).filter (fun r => !(registeredCyclicExclusions n).contains r)

private theorem cover_after_cyclic_lowering {p : List Nat} {excluded : List (List Nat)} {hints}
    (subset : excluded ⊆ registeredCyclicExclusions 4)
    (covered : PackedOrdersCovered 4 ((ordersFor 4 p).filter (fun r => !excluded.contains r)) hints) :
    PackedOrdersCovered 4 (ordersAfterCyclicLowering 4 p) hints := by
  intro r listed
  obtain ⟨member, kept⟩ := List.mem_filter.mp listed
  have absent : r ∉ registeredCyclicExclusions 4 := by simpa using kept
  have alsoAbsent : r ∉ excluded := fun known => absent (subset known)
  exact covered r (List.mem_filter.mpr ⟨member, by simpa using alsoAbsent⟩)

private def fiveCasesAfterLowering : List (FiveProfileCertificate (ordersAfterCyclicLowering 4)) := [
  ⟨[3,6,3,2],Five3632.hints,Five3632.hints_checked,
    cover_after_cyclic_lowering (cyclicExclusions_subset 4) Five3632.covered⟩,
  ⟨[2,4,6,2],Five2462.hints,Five2462.hints_checked,
    cover_after_cyclic_lowering (cyclicExclusions_subset 4) Five2462.covered⟩,
  ⟨[2,6,4,2],Five2642.hints,Five2642.hints_checked,
    cover_after_cyclic_lowering exclusions2642_subset Five2642.covered⟩,
  ⟨[3,2,6,3],Five3263.hints,Five3263.hints_checked,
    cover_after_cyclic_lowering exclusions3263_subset Five3263.covered⟩,
  ⟨[3,3,6,2],Five3362.hints,Five3362.hints_checked,
    cover_after_cyclic_lowering exclusions3362_subset Five3362.covered⟩
]

private def findFiveCaseAfterLowering (p : List Nat) :
    Option (FiveProfileCertificate (ordersAfterCyclicLowering 4)) :=
  fiveCasesAfterLowering.find? (fun row => row.profile == p)

def certifiedProfiles (n : Nat) : List (List Nat) :=
  if n = 4 then
    fiveCases.map FiveProfileCertificate.profile ++ emptyFiveProfiles
  else if n = 6 then
    [4,2,2,2,2,2] :: [3,2,2,2,2,3] :: [3,2,3,2,2,2] :: emptySevenProfiles
  else []

private theorem extraCounts (w : List (Fin 4)) :
    w.count 0 + w.count 1 + w.count 2 + w.count 3 = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have val := i.isLt
    have values : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      rcases values with eq | eq | eq | eq
      · exact .inl (Fin.ext eq)
      · exact .inr (.inl (Fin.ext eq))
      · exact .inr (.inr (.inl (Fin.ext eq)))
      · exact .inr (.inr (.inr (Fin.ext eq)))
    rcases choices with rfl | rfl | rfl | rfl <;> simp <;> omega

private def largeFirstProfiles : List (List Nat) :=
  [0,1,2].flatMap fun a => [0,1,2].flatMap fun b =>
    [0,1,2].filterMap fun c =>
      if a+b+c ≤ 2 then some [8-(a+b+c),2+a,2+b,2+c] else none

/-- Every five-strand profile with six or more occurrences of the first generator is certified. -/
theorem certifiedProfiles_of_first_ge_six (p : List Nat)
    (profile : p ∈ TwelveCrossing.multiplicityProfiles 4 6) (first : 6 ≤ p.headD 0) :
    p ∈ certifiedProfiles 4 := by
  obtain ⟨extra, length, rfl⟩ := TwelveCrossing.exists_extra_of_mem_multiplicityProfiles profile
  have counts := (extraCounts extra).trans length
  change 6 ≤ 2 + extra.count 0 at first
  let a := extra.count 1
  let b := extra.count 2
  let c := extra.count 3
  have total : extra.count 0 + a + b + c = 6 := counts
  have bound : a+b+c ≤ 2 := by omega
  have head : 8-(a+b+c) = 2 + extra.count 0 := by omega
  have within (i : Nat) (le : i ≤ 2) : i ∈ [0,1,2] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have listed : TwelveCrossing.profileFor extra ∈ largeFirstProfiles := by
    apply List.mem_flatMap.mpr
    refine ⟨a, within a (by omega), List.mem_flatMap.mpr ?_⟩
    refine ⟨b, within b (by omega), List.mem_filterMap.mpr ?_⟩
    refine ⟨c, within c (by omega), ?_⟩
    rw [ite_eq_left bound, head]
    rfl
  have checked : largeFirstProfiles.all (fiveCases.map FiveProfileCertificate.profile).contains = true := by
    decide +kernel
  exact List.mem_append_left _ (List.contains_iff_mem.mp (List.all_eq_true.mp checked _ listed))

private theorem perm_replicate_prefix {α : Type} [BEq α] [LawfulBEq α] (a : α)
    (w : List α) (k : Nat) (count : k ≤ w.count a) :
    ∃ rest, w.Perm (List.replicate k a ++ rest) := by
  induction k generalizing w with
  | zero => exact ⟨w, .refl _⟩
  | succ k ih =>
    have present := List.count_pos_iff.mp (show 0 < w.count a by omega)
    have remaining : k ≤ (w.erase a).count a := by
      rw [List.count_erase_self]
      omega
    obtain ⟨rest, same⟩ := ih _ remaining
    exact ⟨rest, (List.perm_cons_erase present).trans (same.cons a)⟩

private def profilesWithSeven : List (List Nat) :=
  (List.finRange 4).flatMap fun a =>
    (List.finRange 4).map fun b => TwelveCrossing.profileFor (List.replicate 5 a ++ [b])

/-- At fourteen crossings, every five-strand profile with a generator occurring at least seven times is certified. -/
theorem certifiedProfiles_of_multiplicity_ge_seven (p : List Nat)
    (profile : p ∈ TwelveCrossing.multiplicityProfiles 4 6)
    (large : ∃ m ∈ p, 7 ≤ m) : p ∈ certifiedProfiles 4 := by
  obtain ⟨extra, length, rfl⟩ := TwelveCrossing.exists_extra_of_mem_multiplicityProfiles profile
  obtain ⟨m, inProfile, many⟩ := large
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp inProfile
  obtain ⟨rest, same⟩ := perm_replicate_prefix a extra 5 (by omega)
  have size := same.length_eq
  rw [length, List.length_append, List.length_replicate] at size
  have one : rest.length = 1 := by omega
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp one
  have equal : TwelveCrossing.profileFor extra =
      TwelveCrossing.profileFor (List.replicate 5 a ++ [b]) := by
    unfold TwelveCrossing.profileFor
    exact List.map_congr_left (fun i _ => congrArg (2 + ·) (same.count_eq i))
  have listed : TwelveCrossing.profileFor extra ∈ profilesWithSeven := by
    rw [equal]
    exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_map_of_mem (List.mem_finRange b)⟩
  have checked : profilesWithSeven.all (fun q =>
      (fiveCases.map FiveProfileCertificate.profile).contains q || !reflectionProfilePass 4 q) = true :=
    by decide +kernel
  change TwelveCrossing.profileFor extra ∈ fiveCases.map FiveProfileCertificate.profile ++ emptyFiveProfiles
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp checked _ listed) with explicit | empty
  · exact List.mem_append_left _ (List.contains_iff_mem.mp explicit)
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨profile, empty⟩)

def profileHints (n : Nat) (p r : List Nat) : List LoweringHint :=
  if n = 4 then
    match findFiveCase p with
    | some row => row.hints r
    | none => ((findFiveCaseAfterLowering p).map (fun row => row.hints r)).getD (defaultFiveHints r)
  else loweringHints (decodeIndices n r)

theorem profileHints_checked (n : Nat) (p r : List Nat) :
    (profileHints n p r).all (checkLoweringHint (decodeIndices n r)) = true := by
  by_cases width : n = 4
  · subst n
    cases h : findFiveCase p with
    | none =>
      cases afterLowering : findFiveCaseAfterLowering p with
      | none => simpa [profileHints,h,afterLowering,defaultFiveHints] using loweringHints_checked (decodeIndices 4 r)
      | some row => simpa [profileHints,h,afterLowering] using row.hints_checked r
    | some row => simpa [profileHints,h] using row.hints_checked r
  · simpa [profileHints,width] using loweringHints_checked (decodeIndices n r)

theorem certifiedProfiles_sound (n : Nat) (p : List Nat) (listed : p ∈ certifiedProfiles n) :
    PackedOrdersCovered n (ordersFor n p) (profileHints n p) := by
  by_cases width : n = 4
  · subst n
    change p ∈ fiveCases.map FiveProfileCertificate.profile ++ emptyFiveProfiles at listed
    rcases List.mem_append.mp listed with covered | empty
    · cases h : findFiveCase p with
      | none =>
        obtain ⟨row,member,rfl⟩ := List.mem_map.mp covered
        have missing := List.find?_eq_none.mp h row member
        simp at missing
      | some row =>
        have accepted : (row.profile == p) = true :=
          List.find?_some (p := fun entry : FiveProfileCertificate (ordersFor 4) => entry.profile == p) (a := row) h
        have eq := beq_iff_eq.mp accepted
        subst p
        intro r hr
        simpa [profileHints,h] using row.covered r hr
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

/-- Profiles covered once orders with checked cyclic lowerings are removed. -/
def certifiedProfilesAfterCyclicLowering (n : Nat) : List (List Nat) :=
  certifiedProfiles n ++ (if n = 4 then fiveCasesAfterLowering.map FiveProfileCertificate.profile else [])

/-- Test a five-strand profile without enumerating the profiles rejected by reflection. -/
def fiveProfileCovered (p : List Nat) : Bool :=
  (fiveCases.map FiveProfileCertificate.profile).contains p || !reflectionProfilePass 4 p ||
    (fiveCasesAfterLowering.map FiveProfileCertificate.profile).contains p

theorem fiveProfileCovered_iff {p : List Nat} (profile : p ∈ TwelveCrossing.multiplicityProfiles 4 6) :
    fiveProfileCovered p = true ↔ p ∈ certifiedProfilesAfterCyclicLowering 4 := by
  simp [fiveProfileCovered, certifiedProfilesAfterCyclicLowering, certifiedProfiles, emptyFiveProfiles,
    profile, or_assoc]

private def profilesWithSix : List (List Nat) :=
  (List.finRange 4).flatMap fun a =>
    (List.finRange 4).flatMap fun b =>
      (List.finRange 4).map fun c => TwelveCrossing.profileFor (List.replicate 4 a ++ [b,c])

/-- At fourteen crossings, every five-strand profile with a generator occurring at least six times is covered. -/
theorem certifiedProfilesAfterCyclicLowering_of_multiplicity_ge_six (p : List Nat)
    (profile : p ∈ TwelveCrossing.multiplicityProfiles 4 6)
    (large : ∃ m ∈ p, 6 ≤ m) : p ∈ certifiedProfilesAfterCyclicLowering 4 := by
  obtain ⟨extra, length, rfl⟩ := TwelveCrossing.exists_extra_of_mem_multiplicityProfiles profile
  obtain ⟨m, inProfile, many⟩ := large
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp inProfile
  obtain ⟨rest, same⟩ := perm_replicate_prefix a extra 4 (by omega)
  have size := same.length_eq
  rw [length, List.length_append, List.length_replicate] at size
  cases rest with
  | nil => simp at size
  | cons b tail =>
    have one : tail.length = 1 := by
      simp at size
      omega
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp one
    have equal : TwelveCrossing.profileFor extra =
        TwelveCrossing.profileFor (List.replicate 4 a ++ [b,c]) := by
      unfold TwelveCrossing.profileFor
      exact List.map_congr_left (fun i _ => congrArg (2 + ·) (same.count_eq i))
    have listed : TwelveCrossing.profileFor extra ∈ profilesWithSix := by
      rw [equal]
      exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_flatMap.mpr
        ⟨b, List.mem_finRange b, List.mem_map_of_mem (List.mem_finRange c)⟩⟩
    have checked : profilesWithSix.all (fun q =>
        (fiveCases.map FiveProfileCertificate.profile).contains q ||
        (fiveCasesAfterLowering.map FiveProfileCertificate.profile).contains q ||
        !reflectionProfilePass 4 q) = true := by decide +kernel
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp checked _ listed) with explicit | empty
    · rcases Bool.or_eq_true_iff.mp explicit with full | retained
      · exact List.mem_append_left _ (List.mem_append_left _ (List.contains_iff_mem.mp full))
      · exact List.mem_append_right _ (List.contains_iff_mem.mp retained)
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨profile, empty⟩))

/-- Each generator occurs at most five times in an uncovered five-strand profile. -/
theorem multiplicity_le_five_of_uncertified_profile {p : List Nat}
    (profile : p ∈ TwelveCrossing.multiplicityProfiles 4 6)
    (uncovered : p ∉ certifiedProfilesAfterCyclicLowering 4)
    {m : Nat} (listed : m ∈ p) : m ≤ 5 := by
  by_cases small : m ≤ 5
  · exact small
  · exact (uncovered (certifiedProfilesAfterCyclicLowering_of_multiplicity_ge_six p profile
      ⟨m, listed, by omega⟩)).elim

theorem certifiedProfilesAfterCyclicLowering_sound (n : Nat) (p : List Nat)
    (listed : p ∈ certifiedProfilesAfterCyclicLowering n) :
    PackedOrdersCovered n (ordersAfterCyclicLowering n p) (profileHints n p) := by
  by_cases full : p ∈ certifiedProfiles n
  · intro r hr
    exact certifiedProfiles_sound n p full r (List.mem_filter.mp hr).1
  have filtered := (List.mem_append.mp listed).resolve_left full
  by_cases width : n = 4
  · subst n
    have noFull : findFiveCase p = none := by
      cases h : findFiveCase p with
      | none => rfl
      | some row =>
        have accepted : (row.profile == p) = true := List.find?_some
          (p := fun entry : FiveProfileCertificate (ordersFor 4) => entry.profile == p) (a := row) h
        have same := beq_iff_eq.mp accepted
        have inTable : row ∈ fiveCases := List.mem_of_find?_eq_some h
        have inFull : p ∈ certifiedProfiles 4 := List.mem_append_left _
          (List.mem_map.mpr ⟨row,inTable,same⟩)
        exact (full inFull).elim
    have inFiltered : p ∈ fiveCasesAfterLowering.map FiveProfileCertificate.profile := by
      simpa using filtered
    cases h : findFiveCaseAfterLowering p with
    | none =>
      obtain ⟨row,member,rfl⟩ := List.mem_map.mp inFiltered
      have missing := List.find?_eq_none.mp h row member
      simp at missing
    | some row =>
      have accepted : (row.profile == p) = true := List.find?_some
        (p := fun entry : FiveProfileCertificate (ordersAfterCyclicLowering 4) => entry.profile == p) (a := row) h
      have same := beq_iff_eq.mp accepted
      subst p
      intro r hr
      simpa [profileHints,noFull,h] using row.covered r hr
  · simp [width] at filtered

def certifiedSignings : List Braid :=
  FiveBandCases.signings ++ (Seven422222Signings.signings.map fun w => ⟨6,w⟩) ++
    SevenFrontier.certifiedSignings

theorem certifiedSignings_sound (b : Braid) (listed : b ∈ certifiedSignings)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  rcases List.mem_append.mp listed with old | recent
  · rcases List.mem_append.mp old with band | direct
    · exact FiveBandCases.detects b band knot unit
    · obtain ⟨w,member,rfl⟩ := List.mem_map.mp direct
      exact Seven422222Signings.detects w member knot unit
  · exact SevenFrontier.detects b recent knot unit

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
  if n = 6 then [Seven422222Order.order,Seven322223.third] ++ SevenFrontier.coveredOrders else []

/-- Restrict fourteen crossings after removing orders lowered by cycles and symmetries. -/
theorem reduce_to_unresolved_orders_after_symmetry_lowering (b : Braid) (length : b.word.length ≤ 14)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 4 ∨ n = 6) ∧
      ∃ p ∈ TwelveCrossing.multiplicityProfiles n (14-2*n), p ∉ certifiedProfilesAfterCyclicLowering n ∧
      ∃ r ∈ ordersFor n p, r ∉ registeredOrderExclusions n ∧ r ∉ certifiedOrders n ∧
      ∃ w ∈ signedPackedCandidates n r (profileHints n p r),
        (⟨n,w⟩ : Braid) ∉ certifiedSignings ∧ IsKnot ⟨n,w⟩ ∧
        jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) := by
  rcases reduce_to_packed_signings_avoiding_with_minimum (fun n r => r ∈ registeredOrderExclusions n)
      (fun w least minimum knot unit listed =>
        orderExclusion_contradicts_minimum w listed least minimum knot unit)
      profileHints (fun n _ p _ r _ => profileHints_checked n p r) b length knot unit with done |
    ⟨n,width,p,profile,r,listed,unlowered,w,eligible,wKnot,wUnit,equiv⟩
  · exact .inl done
  · by_cases covered : p ∈ certifiedProfilesAfterCyclicLowering n
    · have kept : r ∈ ordersAfterCyclicLowering n p :=
        List.mem_filter.mpr ⟨listed, by
          have absent : r ∉ registeredCyclicExclusions n :=
            fun h => unlowered (registeredCyclicExclusions_subset n h)
          simpa using absent⟩
      exact .inl (equiv.mpr (certifiedProfilesAfterCyclicLowering_sound n p covered r kept w eligible wKnot wUnit))
    by_cases verified : (⟨n,w⟩ : Braid) ∈ certifiedSignings
    · exact .inl (equiv.mpr (certifiedSignings_sound _ verified wKnot wUnit))
    by_cases resolved : r ∈ certifiedOrders n
    · rcases width with rfl | rfl
      · simp [certifiedOrders] at resolved
      · have resolved' : r ∈ [Seven422222Order.order,Seven322223.third] ++ SevenFrontier.coveredOrders := by
          simpa only [certifiedOrders, ite_true] using resolved
        rcases List.mem_append.mp resolved' with initial | recent
        · have options : r = Seven422222Order.order ∨ r = Seven322223.third := by simpa using initial
          rcases options with rfl | rfl
          · exact .inl (equiv.mpr (Seven422222Order.detects eligible wKnot wUnit))
          · exact .inl (equiv.mpr (Seven322223.Third.detects eligible wKnot wUnit))
        · exact .inl (equiv.mpr (SevenFrontier.detectsOrder recent eligible wKnot wUnit))
    · exact .inr ⟨n,width,p,profile,covered,r,listed,unlowered,resolved,
        w,eligible,verified,wKnot,wUnit,equiv⟩

/-- Restrict fourteen crossings after removing orders with a checked cyclic lowering. -/
theorem reduce_to_unresolved_orders_after_cyclic_lowering (b : Braid) (length : b.word.length ≤ 14)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 4 ∨ n = 6) ∧
      ∃ p ∈ TwelveCrossing.multiplicityProfiles n (14-2*n), p ∉ certifiedProfilesAfterCyclicLowering n ∧
      ∃ r ∈ ordersFor n p, r ∉ registeredCyclicExclusions n ∧ r ∉ certifiedOrders n ∧
      ∃ w ∈ signedPackedCandidates n r (profileHints n p r),
        (⟨n,w⟩ : Braid) ∉ certifiedSignings ∧ IsKnot ⟨n,w⟩ ∧
        jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) := by
  rcases reduce_to_unresolved_orders_after_symmetry_lowering b length knot unit with done |
    ⟨n,width,p,profile,uncovered,r,listed,unlowered,unverified,w,eligible,unresolved,wKnot,wUnit,equiv⟩
  · exact .inl done
  · exact .inr ⟨n,width,p,profile,uncovered,r,listed,
      fun h => unlowered (registeredCyclicExclusions_subset n h),unverified,
      w,eligible,unresolved,wKnot,wUnit,equiv⟩

/-- Restrict fourteen crossings after removing orders with a checked cyclic lowering. -/
theorem reduce_to_unresolved_orders_without_cyclic_lowering (b : Braid) (length : b.word.length ≤ 14)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 4 ∨ n = 6) ∧
      ∃ p ∈ TwelveCrossing.multiplicityProfiles n (14-2*n), p ∉ certifiedProfiles n ∧
      ∃ r ∈ ordersFor n p, r ∉ cyclicExclusions n ∧ r ∉ certifiedOrders n ∧
      ∃ w ∈ signedPackedCandidates n r (profileHints n p r),
        (⟨n,w⟩ : Braid) ∉ certifiedSignings ∧ IsKnot ⟨n,w⟩ ∧
        jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) := by
  rcases reduce_to_unresolved_orders_after_cyclic_lowering b length knot unit with done |
    ⟨n,width,p,profile,uncovered,r,listed,unlowered,unverified,w,eligible,unresolved,wKnot,wUnit,equiv⟩
  · exact .inl done
  · exact .inr ⟨n,width,p,profile,fun h => uncovered (List.mem_append_left _ h),
      r,listed,fun h => unlowered (cyclicExclusions_subset n h),unverified,
      w,eligible,unresolved,wKnot,wUnit,equiv⟩

/-- Restrict either fourteen-crossing width to the unchecked profiles and orders. -/
theorem reduce_to_unresolved_orders (b : Braid) (length : b.word.length ≤ 14)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 4 ∨ n = 6) ∧
      ∃ p ∈ TwelveCrossing.multiplicityProfiles n (14-2*n), p ∉ certifiedProfiles n ∧
      ∃ r ∈ ordersFor n p, r ∉ certifiedOrders n ∧
      ∃ w ∈ signedPackedCandidates n r (profileHints n p r),
        (⟨n,w⟩ : Braid) ∉ certifiedSignings ∧ IsKnot ⟨n,w⟩ ∧
        jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) := by
  rcases reduce_to_unresolved_orders_without_cyclic_lowering b length knot unit with done |
    ⟨n,width,p,profile,uncovered,r,listed,_,unverified,w,eligible,unresolved,wKnot,wUnit,equiv⟩
  · exact .inl done
  · exact .inr ⟨n,width,p,profile,uncovered,r,listed,unverified,w,eligible,unresolved,wKnot,wUnit,equiv⟩

end Jones.FourteenCrossing
