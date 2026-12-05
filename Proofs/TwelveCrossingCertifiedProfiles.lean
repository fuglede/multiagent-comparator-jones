import Proofs.TwelveCrossingEmptyProfiles
import Proofs.TwelveCrossingTwoFourThreeThree
import Proofs.TwelveCrossingPacked2253
import Proofs.TwelveCrossingPacked2262
import Proofs.TwelveCrossingPacked2343
import Proofs.TwelveCrossingPacked2622
import Proofs.TwelveCrossingPacked3234
import Proofs.TwelveCrossingPacked3423
import Proofs.TwelveCrossingPacked4224
import Proofs.TwelveCrossingPacked4233
import Proofs.TwelveCrossingPacked4242
import Proofs.TwelveCrossingPacked4323
import Proofs.TwelveCrossingPacked5223
import Proofs.TwelveCrossingPacked5232
import Proofs.TwelveCrossingPacked5322
import Proofs.TwelveCrossingSixOuterCrossings

namespace Jones.TwelveCrossing

open AdjacentProjection

/-- Multiplicity profiles whose unsigned orders and signed survivors have been checked. -/
def certifiedProfiles : List (List Nat) :=
  emptyProfiles ++ [[6, 2, 2, 2], [2, 2, 2, 6], [2, 4, 3, 3], [2, 2, 5, 3], [2, 2, 6, 2], [2, 3, 4, 3],
    [2, 6, 2, 2], [3, 2, 3, 4], [3, 4, 2, 3], [4, 2, 2, 4], [4, 2, 3, 3], [4, 2, 4, 2], [4, 3, 2, 3], [5, 2, 2, 3], [5, 2, 3, 2], [5, 3, 2, 2]]

theorem certifiedProfiles_length : certifiedProfiles.length = 24 := by decide +kernel

theorem uncertifiedProfiles_length :
    (profiles.filter fun p => !certifiedProfiles.contains p).length = 11 := by decide +kernel

theorem certify_profile_order {p : List Nat} (checked : p ∈ certifiedProfiles)
    (r : List Nat) (listed : r ∈ ordersFor p) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ := by
  rcases List.mem_append.mp checked with empty | checked
  · rw [ordersFor_eq_nil_of_emptyProfiles empty] at listed
    simp at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at checked
  rcases checked with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h,valid,empty⟩ := SixOuterCrossings.certify_order r (Or.inl listed)
    refine ⟨h,valid,?_⟩
    simp [empty]
  · obtain ⟨h,valid,empty⟩ := SixOuterCrossings.certify_order r (Or.inr listed)
    refine ⟨h,valid,?_⟩
    simp [empty]
  · obtain ⟨h,valid,proved⟩ := TwoFourThreeThree.certify_order r listed
    exact ⟨h,valid,fun w member _ _ => proved w member⟩
  · exact PackedProfiles.certify2253 r listed
  · exact PackedProfiles.certify2262 r listed
  · exact PackedProfiles.certify2343 r listed
  · exact PackedProfiles.certify2622 r listed
  · exact PackedProfiles.certify3234 r listed
  · exact PackedProfiles.certify3423 r listed
  · exact PackedProfiles.certify4224 r listed
  · exact PackedProfiles.certify4233 r listed
  · exact PackedProfiles.certify4242 r listed
  · exact PackedProfiles.certify4323 r listed
  · exact PackedProfiles.certify5223 r listed
  · exact PackedProfiles.certify5232 r listed
  · exact PackedProfiles.certify5322 r listed

/-- Any surviving twelve-crossing counterexample lies in an unresolved profile
and has a reversal-minimal unsigned order. -/
theorem reduce_twelve_to_uncertified_reversal_orders
    (b : Braid) (length : b.word.length ≤ 12) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ p ∈ profiles, p ∉ certifiedProfiles ∧ ∃ r ∈ ordersFor p, reversalMinimum 4 r = true ∧
      ∃ w ∈ candidatesWithHints r [],
        IsKnot ⟨4,w⟩ ∧ jonesCoefficient ⟨4,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨4,w⟩) := by
  classical
  have certified (r : List Nat) (member : ∃ p ∈ certifiedProfiles, r ∈ ordersFor p) :
      ∃ h : List LoweringHint,
        h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
          ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
            jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ := by
    obtain ⟨p,checked,listed⟩ := member
    exact certify_profile_order checked r listed
  let hints (r : List Nat) := if member : ∃ p ∈ certifiedProfiles, r ∈ ordersFor p then
    (certified r member).choose else []
  have hintsValid (r : List Nat) : (hints r).all (checkLoweringHint (decodeIndices 4 r)) = true := by
    by_cases done : ∃ p ∈ certifiedProfiles, r ∈ ordersFor p
    · simpa only [hints, dite_eq_left done] using (certified r done).choose_spec.1
    · simp [hints,done]
  rcases reduce_twelve_using_hints_with_reversal hints (fun r _ => hintsValid r)
      FourStrandEleven.detects_for_word_length_le_eleven b length knot unit with found |
    ⟨r, order, reversal, w, listed, wKnot, wUnit, equivalent⟩
  · exact .inl found
  · by_cases done : ∃ p ∈ certifiedProfiles, r ∈ ordersFor p
    · have h : w ∈ candidatesWithHints r (certified r done).choose := by
        simpa only [hints, dite_eq_left done] using listed
      exact .inl (equivalent.mpr ((certified r done).choose_spec.2 w h wKnot wUnit))
    · obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp order
      have outside : p ∉ certifiedProfiles := fun hp' => done ⟨p,hp',hr⟩
      have listed' : w ∈ candidatesWithHints r [] := by
        simpa only [hints, dite_eq_right done] using listed
      exact .inr ⟨p,hp,outside,r,hr,reversal,w,listed',wKnot,wUnit,equivalent⟩

/-- Any surviving twelve-crossing counterexample lies in an unresolved multiplicity profile. -/
theorem reduce_twelve_to_uncertified_profiles
    (b : Braid) (length : b.word.length ≤ 12) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ p ∈ profiles, p ∉ certifiedProfiles ∧ ∃ r ∈ ordersFor p,
      ∃ w ∈ candidatesWithHints r [],
        IsKnot ⟨4,w⟩ ∧ jonesCoefficient ⟨4,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨4,w⟩) := by
  rcases reduce_twelve_to_uncertified_reversal_orders b length knot unit with done |
    ⟨p,profile,unresolved,r,order,_,rest⟩
  · exact .inl done
  · exact .inr ⟨p,profile,unresolved,r,order,rest⟩

/-- Checked certificates for the remaining reversal-minimal orders would
complete detection through twelve crossings. -/
theorem detect_twelve_of_remaining_reversal_certificates
    (certify : ∀ p ∈ profiles, p ∉ certifiedProfiles → ∀ r ∈ reversalOrdersFor p,
      ∃ hints : List LoweringHint,
        hints.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r hints, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩)
    (b : Braid) (length : b.word.length ≤ 12) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  refine detect_twelve_of_reversal_certificates FourStrandEleven.detects_for_word_length_le_eleven
    (fun r listed reversal => ?_) b length knot unit
  obtain ⟨p,profile,order⟩ := List.mem_flatMap.mp listed
  by_cases checked : p ∈ certifiedProfiles
  · exact certify_profile_order checked r order
  · exact certify p profile checked r (List.mem_filter.mpr ⟨order,reversal⟩)

end Jones.TwelveCrossing
