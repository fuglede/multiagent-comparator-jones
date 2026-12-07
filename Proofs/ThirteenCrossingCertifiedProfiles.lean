import Proofs.ThirteenCrossingEmptyProfiles
import Proofs.ThirteenCrossingProfile823
import Proofs.ThirteenCrossingProfile832
import Proofs.ThirteenCrossingProfile922
import Proofs.ThirteenCrossingProfile22522
import Proofs.ThirteenCrossingProfile32224
import Proofs.ThirteenCrossingProfile52222
import Proofs.ThirteenCrossingHintedProfiles.Profile22252
import Proofs.ThirteenCrossingHintedProfiles.Profile22342
import Proofs.ThirteenCrossingHintedProfiles.Profile22432
import Proofs.ThirteenCrossingHintedProfiles.Profile23242
import Proofs.ThirteenCrossingHintedProfiles.Profile23332
import Proofs.ThirteenCrossingHintedProfiles.Profile23422
import Proofs.ThirteenCrossingHintedProfiles.Profile24232
import Proofs.ThirteenCrossingHintedProfiles.Profile24322
import Proofs.ThirteenCrossingHintedProfiles.Profile25222
import Proofs.ThirteenCrossingHintedProfiles.Profile283
import Proofs.ThirteenCrossingHintedProfiles.Profile292
import Proofs.ThirteenCrossingHintedProfiles.Profile32233
import Proofs.ThirteenCrossingHintedProfiles.Profile32242
import Proofs.ThirteenCrossingHintedProfiles.Profile32323
import Proofs.ThirteenCrossingHintedProfiles.Profile32332
import Proofs.ThirteenCrossingHintedProfiles.Profile32422
import Proofs.ThirteenCrossingHintedProfiles.Profile355
import Proofs.ThirteenCrossingHintedProfiles.Profile364
import Proofs.ThirteenCrossingHintedProfiles.Profile373
import Proofs.ThirteenCrossingHintedProfiles.Profile382
import Proofs.ThirteenCrossingHintedProfiles.Profile33223
import Proofs.ThirteenCrossingHintedProfiles.Profile33322Complete
import Proofs.ThirteenCrossingHintedProfiles.Profile34222
import Proofs.ThirteenCrossingHintedProfiles.Profile42223
import Proofs.ThirteenCrossingHintedProfiles.Profile42232
import Proofs.ThirteenCrossingHintedProfiles.Profile42322
import Proofs.ThirteenCrossingHintedProfiles.Profile436
import Proofs.ThirteenCrossingHintedProfiles.Profile43222
import Proofs.ThirteenCrossingHintedProfiles.Profile445
import Proofs.ThirteenCrossingHintedProfiles.Profile454
import Proofs.ThirteenCrossingHintedProfiles.Profile463
import Proofs.ThirteenCrossingHintedProfiles.Profile472
import Proofs.ThirteenCrossingHintedProfiles.Profile526
import Proofs.ThirteenCrossingHintedProfiles.Profile535
import Proofs.ThirteenCrossingHintedProfiles.Profile544
import Proofs.ThirteenCrossingHintedProfiles.Profile553
import Proofs.ThirteenCrossingHintedProfiles.Profile562
import Proofs.ThirteenCrossingHintedProfiles.Profile625
import Proofs.ThirteenCrossingHintedProfiles.Profile634
import Proofs.ThirteenCrossingHintedProfiles.Profile643
import Proofs.ThirteenCrossingHintedProfiles.Profile652
import Proofs.ThirteenCrossingHintedProfiles.Profile724
import Proofs.ThirteenCrossingHintedProfiles.Profile733
import Proofs.ThirteenCrossingHintedProfiles.Profile742

/-! The completed thirteen-crossing profiles and the remaining detection statement. -/

namespace Jones.ThirteenCrossing

def reflectionExcludedProfiles (n : Nat) : List (List Nat) :=
  (TwelveCrossing.multiplicityProfiles n (13-2*n)).filter fun p => !reflectionProfilePass n p

def certifiedProfiles (n : Nat) : List (List Nat) :=
  (if n = 3 then [[9,2,2],[8,2,3],[8,3,2]]
    else if n = 5 then [[3,2,2,2,4],[5,2,2,2,2],[2,2,5,2,2]] else []) ++
  (reflectionExcludedProfiles n ++ emptyProfiles n)

theorem certifiedProfiles_covered (n : Nat) (p : List Nat) (member : p ∈ certifiedProfiles n) :
    OrdersCovered n (ordersFor n p) := by
  rcases List.mem_append.mp member with checked | excluded
  · by_cases width : n = 3
    · subst n
      simp only [ite_true,List.mem_cons,List.mem_nil_iff,or_false] at checked
      rcases checked with rfl | rfl | rfl
      · exact cover922
      · exact cover823
      · exact cover832
    · by_cases wider : n = 5
      · subst n
        simp only [width,ite_false,ite_true,List.mem_cons,List.mem_nil_iff,or_false] at checked
        rcases checked with rfl | rfl | rfl
        · exact cover32224
        · exact cover52222
        · exact cover22522
      · simp [width,wider] at checked
  · have empty : ordersFor n p = [] := by
      rcases List.mem_append.mp excluded with reflected | checkedEmpty
      · have rejected := (List.mem_filter.mp reflected).2
        rw [Bool.not_eq_true'] at rejected
        exact ordersFor_eq_nil_of_reflectionProfile n p rejected
      · exact ordersFor_eq_nil_of_emptyProfile n p checkedEmpty
    rw [empty]
    intro r listed
    exact (List.not_mem_nil listed).elim

/-- A remaining thirteen-crossing case must come from an uncertified profile. -/
theorem reduce_thirteen_to_remaining_profiles
    (b : Braid) (length : b.word.length ≤ 13) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 3 ∨ n = 5) ∧
      ∃ p ∈ TwelveCrossing.multiplicityProfiles n (13-2*n), p ∉ certifiedProfiles n ∧
        ∃ r ∈ ordersFor n p, ∃ w ∈ signedCandidates n r [], IsKnot ⟨n,w⟩ ∧
          jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) := by
  exact reduce_thirteen_to_uncovered_profiles certifiedProfiles certifiedProfiles_covered b length knot unit

private structure HintedProfileCover (n : Nat) where
  profile : List Nat
  hints : List Nat → List AdjacentProjection.LoweringHint
  checked : ∀ r, (hints r).all
    (AdjacentProjection.checkLoweringHint (AdjacentProjection.decodeIndices n r)) = true
  covered : OrdersCoveredWithHints n (ordersFor n profile) hints

open HintedProfiles in
private def hintedCovers : (n : Nat) → List (HintedProfileCover n)
  | 3 =>
    [⟨[2,8,3], profileLoweringHints 3, profileLoweringHints_checked 3, cover283⟩,
     ⟨[2,9,2], profileLoweringHints 3, profileLoweringHints_checked 3, cover292⟩,
     ⟨[3,5,5], profileLoweringHints 3, profileLoweringHints_checked 3, cover355⟩,
     ⟨[3,6,4], hints364, hints364_checked, cover364⟩,
     ⟨[3,7,3], hints373, hints373_checked, cover373⟩,
     ⟨[3,8,2], hints382, hints382_checked, cover382⟩,
     ⟨[4,3,6], profileLoweringHints 3, profileLoweringHints_checked 3, cover436⟩,
     ⟨[4,4,5], profileLoweringHints 3, profileLoweringHints_checked 3, cover445⟩,
     ⟨[4,5,4], hints454, hints454_checked, cover454⟩,
     ⟨[4,6,3], hints463, hints463_checked, cover463⟩,
     ⟨[4,7,2], hints472, hints472_checked, cover472⟩,
     ⟨[5,2,6], profileLoweringHints 3, profileLoweringHints_checked 3, cover526⟩,
     ⟨[5,3,5], profileLoweringHints 3, profileLoweringHints_checked 3, cover535⟩,
     ⟨[5,4,4], hints544, hints544_checked, cover544⟩,
     ⟨[5,5,3], hints553, hints553_checked, cover553⟩,
     ⟨[5,6,2], hints562, hints562_checked, cover562⟩,
     ⟨[6,2,5], profileLoweringHints 3, profileLoweringHints_checked 3, cover625⟩,
     ⟨[6,3,4], profileLoweringHints 3, profileLoweringHints_checked 3, cover634⟩,
     ⟨[6,4,3], hints643, hints643_checked, cover643⟩,
     ⟨[6,5,2], profileLoweringHints 3, profileLoweringHints_checked 3, cover652⟩,
     ⟨[7,2,4], profileLoweringHints 3, profileLoweringHints_checked 3, cover724⟩,
     ⟨[7,3,3], profileLoweringHints 3, profileLoweringHints_checked 3, cover733⟩,
     ⟨[7,4,2], profileLoweringHints 3, profileLoweringHints_checked 3, cover742⟩]
  | 5 =>
    [⟨[2,2,2,5,2], profileLoweringHints 5, profileLoweringHints_checked 5, cover22252⟩,
     ⟨[2,2,3,4,2], hints22342, hints22342_checked, cover22342⟩,
     ⟨[2,2,4,3,2], hints22432, hints22432_checked, cover22432⟩,
     ⟨[2,3,2,4,2], profileLoweringHints 5, profileLoweringHints_checked 5, cover23242⟩,
     ⟨[2,3,3,3,2], hints23332, hints23332_checked, cover23332⟩,
     ⟨[2,3,4,2,2], hints23422, hints23422_checked, cover23422⟩,
     ⟨[2,4,2,3,2], hints24232, hints24232_checked, cover24232⟩,
     ⟨[2,4,3,2,2], hints24322, hints24322_checked, cover24322⟩,
     ⟨[2,5,2,2,2], profileLoweringHints 5, profileLoweringHints_checked 5, cover25222⟩,
     ⟨[3,2,2,3,3], hints32233, hints32233_checked, cover32233⟩,
     ⟨[3,2,2,4,2], hints32242, hints32242_checked, cover32242⟩,
     ⟨[3,2,3,2,3], hints32323, hints32323_checked, cover32323⟩,
     ⟨[3,2,3,3,2], hints32332, hints32332_checked, cover32332⟩,
     ⟨[3,2,4,2,2], hints32422, hints32422_checked, cover32422⟩,
     ⟨[3,3,2,2,3], hints33223, hints33223_checked, cover33223⟩,
     ⟨[3,3,3,2,2], hints33322, hints33322_checked, cover33322⟩,
     ⟨[3,4,2,2,2], hints34222, hints34222_checked, cover34222⟩,
     ⟨[4,2,2,2,3], hints42223, hints42223_checked, cover42223⟩,
     ⟨[4,2,2,3,2], hints42232, hints42232_checked, cover42232⟩,
     ⟨[4,2,3,2,2], hints42322, hints42322_checked, cover42322⟩,
     ⟨[4,3,2,2,2], hints43222, hints43222_checked, cover43222⟩]
  | _ => []

/-- Profiles checked with lowering hints, together with the existing cover. -/
def certifiedHintedProfiles (n : Nat) : List (List Nat) :=
  (hintedCovers n).map HintedProfileCover.profile ++ certifiedProfiles n

open HintedProfiles in
def certifiedHintsFor (n : Nat) (p : List Nat) : List Nat → List AdjacentProjection.LoweringHint :=
  (((hintedCovers n).find? (fun cover => cover.profile == p)).map HintedProfileCover.hints).getD
    (profileLoweringHints n)

open HintedProfiles AdjacentProjection in
theorem certifiedHintsFor_checked (n : Nat) (p r : List Nat) :
    (certifiedHintsFor n p r).all (checkLoweringHint (decodeIndices n r)) = true := by
  cases found : (hintedCovers n).find? (fun cover => cover.profile == p) with
  | none => simpa [certifiedHintsFor, found] using profileLoweringHints_checked n r
  | some cover => simpa [certifiedHintsFor, found] using cover.checked r

open HintedProfiles in
theorem certifiedHintedProfiles_covered (n : Nat) (p : List Nat)
    (member : p ∈ certifiedHintedProfiles n) :
    OrdersCoveredWithHints n (ordersFor n p) (certifiedHintsFor n p) := by
  rcases List.mem_append.mp member with checked | existing
  · cases found : (hintedCovers n).find? (fun cover => cover.profile == p) with
    | none =>
      obtain ⟨cover, listed, same⟩ := List.mem_map.mp checked
      exact (List.find?_eq_none.mp found cover listed (beq_iff_eq.mpr same)).elim
    | some cover =>
      have same : cover.profile = p :=
        beq_iff_eq.mp (List.find?_some (p := fun c : HintedProfileCover n => c.profile == p) found)
      have result : OrdersCoveredWithHints n (ordersFor n p) cover.hints := same ▸ cover.covered
      simpa [certifiedHintsFor, found] using result
  · exact (certifiedProfiles_covered n p existing).withHints _

open HintedProfiles in
private theorem certifiedHintsFor_eq_of_remaining {n : Nat} {p : List Nat}
    (remaining : p ∉ certifiedHintedProfiles n) : certifiedHintsFor n p = profileLoweringHints n := by
  cases found : (hintedCovers n).find? (fun cover => cover.profile == p) with
  | none => simp [certifiedHintsFor, found]
  | some cover =>
    have listed := List.mem_of_find?_eq_some found
    have same : cover.profile = p :=
      beq_iff_eq.mp (List.find?_some (p := fun c : HintedProfileCover n => c.profile == p) found)
    have covered : p ∈ (hintedCovers n).map HintedProfileCover.profile := List.mem_map.mpr ⟨cover, listed, same⟩
    exact (remaining (List.mem_append_left _ covered)).elim

open HintedProfiles in
/-- Generate and apply sound lowering hints for every remaining unsigned order. -/
theorem reduce_thirteen_with_computed_hints
    (b : Braid) (length : b.word.length ≤ 13) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 3 ∨ n = 5) ∧
      ∃ p ∈ TwelveCrossing.multiplicityProfiles n (13-2*n), p ∉ certifiedHintedProfiles n ∧
        ∃ r ∈ ordersFor n p,
          ∃ w ∈ signedCandidates n r (profileLoweringHints n r), IsKnot ⟨n,w⟩ ∧
            jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) := by
  rcases reduce_thirteen_to_uncovered_profiles_withProfileHints certifiedHintedProfiles certifiedHintsFor
      (fun n _ p _ r _ => certifiedHintsFor_checked n p r) certifiedHintedProfiles_covered
      b length knot unit with done | ⟨n,width,p,profile,remaining,r,listed,w,eligible,wKnot,wUnit,equiv⟩
  · exact .inl done
  · rw [certifiedHintsFor_eq_of_remaining remaining] at eligible
    exact .inr ⟨n,width,p,profile,remaining,r,listed,w,eligible,wKnot,wUnit,equiv⟩

/-- The profile register covers every four-strand case. -/
theorem remainingFourStrandProfiles_empty :
    ((TwelveCrossing.multiplicityProfiles 3 7).filter (· ∉ certifiedHintedProfiles 3)) = [] := by
  decide +kernel

/-- Every unresolved thirteen-crossing case reduces to a six-strand core. -/
theorem reduce_thirteen_to_six_strands
    (b : Braid) (length : b.word.length ≤ 13) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ p ∈ TwelveCrossing.multiplicityProfiles 5 3, p ∉ certifiedHintedProfiles 5 ∧
      ∃ r ∈ ordersFor 5 p, ∃ w ∈ signedCandidates 5 r (HintedProfiles.profileLoweringHints 5 r),
        IsKnot ⟨5,w⟩ ∧ jonesCoefficient ⟨5,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨5,w⟩) := by
  rcases reduce_thirteen_with_computed_hints b length knot unit with done |
    ⟨n,width,p,profile,remaining,r,listed,w,eligible,wKnot,wUnit,equiv⟩
  · exact .inl done
  · rcases width with rfl | rfl
    · have member : p ∈ (TwelveCrossing.multiplicityProfiles 3 7).filter
          (· ∉ certifiedHintedProfiles 3) := List.mem_filter.mpr ⟨profile, by simpa using remaining⟩
      rw [remainingFourStrandProfiles_empty] at member
      exact (List.not_mem_nil member).elim
    · exact .inr ⟨p,profile,remaining,r,listed,w,eligible,wKnot,wUnit,equiv⟩

/-- The profile still requiring a six-strand detection certificate. -/
theorem remainingSixStrandProfiles_exact :
    ((TwelveCrossing.multiplicityProfiles 5 3).filter (· ∉ certifiedHintedProfiles 5)) =
      [[3,3,2,3,2]] := by
  decide +kernel

/-- Every unresolved thirteen-crossing case lies in the two-profile bound. -/
theorem reduce_thirteen_to_two_six_strand_profiles
    (b : Braid) (length : b.word.length ≤ 13) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ p ∈ [[3,3,3,2,2], [3,3,2,3,2]],
      ∃ r ∈ ordersFor 5 p, ∃ w ∈ signedCandidates 5 r (HintedProfiles.profileLoweringHints 5 r),
        IsKnot ⟨5,w⟩ ∧ jonesCoefficient ⟨5,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨5,w⟩) := by
  rcases reduce_thirteen_to_six_strands b length knot unit with done |
    ⟨p, profile, remaining, r, listed, w, eligible, wKnot, wUnit, equiv⟩
  · exact .inl done
  · have member : p ∈ (TwelveCrossing.multiplicityProfiles 5 3).filter
        (· ∉ certifiedHintedProfiles 5) := List.mem_filter.mpr ⟨profile, by simpa using remaining⟩
    rw [remainingSixStrandProfiles_exact] at member
    exact .inr ⟨p, List.mem_cons_of_mem _ member, r, listed, w, eligible, wKnot, wUnit, equiv⟩

end Jones.ThirteenCrossing
