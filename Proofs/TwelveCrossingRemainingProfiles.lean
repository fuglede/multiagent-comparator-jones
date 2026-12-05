import Proofs.TwelveCrossingCertifiedProfiles
import Proofs.TwelveCrossingPacked3342

namespace Jones.TwelveCrossing

open AdjacentProjection

/-- Profiles covered after restricting to reversal-minimal orders. -/
def reversalCertifiedProfiles : List (List Nat) := [[3, 3, 4, 2]]

/-- Profiles still needed to complete the twelve-crossing cover. -/
def remainingReversalProfiles : List (List Nat) :=
  profiles.filter fun p => !(certifiedProfiles.contains p || reversalCertifiedProfiles.contains p)

theorem remainingReversalProfiles_length : remainingReversalProfiles.length = 10 := by
  decide +kernel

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
  · have eq : p = [3, 3, 4, 2] := by simpa [reversalCertifiedProfiles] using reversal
    subst p
    obtain ⟨order, minimum⟩ := List.mem_filter.mp listed
    exact PackedProfiles.certify3342 r order minimum
  · have ordinaryAbsent : certifiedProfiles.contains p = false :=
      Bool.eq_false_iff.mpr fun member => ordinary (List.contains_iff_mem.mp member)
    have reversalAbsent : reversalCertifiedProfiles.contains p = false :=
      Bool.eq_false_iff.mpr fun member => reversal (List.contains_iff_mem.mp member)
    have remaining : p ∈ remainingReversalProfiles := by
      apply List.mem_filter.mpr
      exact ⟨profile, by rw [ordinaryAbsent, reversalAbsent]; rfl⟩
    exact certify p remaining r listed

end Jones.TwelveCrossing
