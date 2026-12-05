import Proofs.TwelveCrossingCertifiedProfiles
import Proofs.TwelveCrossingPacked2352
import Proofs.TwelveCrossingPacked2442
import Proofs.TwelveCrossingPacked2532
import Proofs.TwelveCrossingPacked3243
import Proofs.TwelveCrossingPacked3252
import Proofs.TwelveCrossingPacked3333
import Proofs.TwelveCrossingPacked3342
import Proofs.TwelveCrossingPacked3432
import Proofs.TwelveCrossingPacked3522
import Proofs.TwelveCrossingPacked4332
import Proofs.TwelveCrossingPacked4422

namespace Jones.TwelveCrossing

open AdjacentProjection

/-- Profiles covered after restricting to reversal-minimal orders. -/
def reversalCertifiedProfiles : List (List Nat) :=
  [[2, 3, 5, 2], [2, 4, 4, 2], [2, 5, 3, 2], [3, 2, 4, 3], [3, 2, 5, 2],
    [3, 3, 3, 3], [3, 3, 4, 2], [3, 4, 3, 2],
    [3, 5, 2, 2], [4, 3, 3, 2], [4, 4, 2, 2]]

/-- Profiles still needed to complete the twelve-crossing cover. -/
def remainingReversalProfiles : List (List Nat) :=
  profiles.filter fun p => !(certifiedProfiles.contains p || reversalCertifiedProfiles.contains p)

theorem remainingReversalProfiles_length : remainingReversalProfiles.length = 0 := by
  decide +kernel

theorem remainingReversalProfiles_eq_nil : remainingReversalProfiles = [] :=
  List.length_eq_zero_iff.mp remainingReversalProfiles_length

theorem certify_reversal_profile_order {p : List Nat} (checked : p ∈ reversalCertifiedProfiles)
    (r : List Nat) (listed : r ∈ reversalOrdersFor p) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ := by
  simp only [reversalCertifiedProfiles, List.mem_cons, List.not_mem_nil, or_false] at checked
  rcases checked with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PackedProfiles.certify2352 r listed
  · exact PackedProfiles.certify2442 r listed
  · exact PackedProfiles.certify2532 r listed
  · exact PackedProfiles.certify3243 r listed
  · exact PackedProfiles.certify3252 r listed
  · exact PackedProfiles.certify3333 r listed
  · obtain ⟨order, minimum⟩ := List.mem_filter.mp listed
    exact PackedProfiles.certify3342 r order minimum
  · exact PackedProfiles.certify3432 r listed
  · exact PackedProfiles.certify3522 r listed
  · exact PackedProfiles.certify4332 r listed
  · exact PackedProfiles.certify4422 r listed

/-- Checked order certificates for the remaining profiles suffice for twelve-crossing detection. -/
theorem detect_twelve_of_remaining_profiles
    (certify : ∀ p ∈ remainingReversalProfiles, ∀ r ∈ reversalOrdersFor p,
      ∃ hints : List LoweringHint,
        hints.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r hints, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩)
    (b : Braid) (length : b.word.length ≤ 12) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  refine detect_twelve_of_remaining_reversal_certificates ?_ b length knot unit
  intro p profile ordinary r listed
  by_cases reversal : p ∈ reversalCertifiedProfiles
  · exact certify_reversal_profile_order reversal r listed
  · have ordinaryAbsent : certifiedProfiles.contains p = false :=
      Bool.eq_false_iff.mpr fun member => ordinary (List.contains_iff_mem.mp member)
    have reversalAbsent : reversalCertifiedProfiles.contains p = false :=
      Bool.eq_false_iff.mpr fun member => reversal (List.contains_iff_mem.mp member)
    have remaining : p ∈ remainingReversalProfiles := by
      apply List.mem_filter.mpr
      exact ⟨profile, by rw [ordinaryAbsent, reversalAbsent]; rfl⟩
    exact certify p remaining r listed

end Jones.TwelveCrossing
