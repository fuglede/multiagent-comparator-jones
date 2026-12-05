import Proofs.TwelveCrossingRemainingProfiles
import Proofs.TwelveCrossingPacked2442
import Proofs.TwelveCrossingPacked3243
import Proofs.TwelveCrossingPacked3252
import Proofs.TwelveCrossingPacked3333

/-! Extend the shared twelve-crossing cover with four reversal-minimal profiles. -/

namespace Jones.TwelveCrossing

open AdjacentProjection

private def additionalReversalProfiles : List (List Nat) :=
  [[2, 4, 4, 2], [3, 2, 4, 3], [3, 2, 5, 2], [3, 3, 3, 3]]

/-- The outstanding multiplicity profiles after all certificates imported here. -/
def pendingReversalProfiles : List (List Nat) :=
  remainingReversalProfiles.filter fun p => !additionalReversalProfiles.contains p

theorem pendingReversalProfiles_eq :
    pendingReversalProfiles = [[3, 5, 2, 2], [3, 4, 3, 2]] := by decide +kernel

private theorem certify_additional_profile {p : List Nat} (checked : p ∈ additionalReversalProfiles)
    (r : List Nat) (listed : r ∈ reversalOrdersFor p) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ := by
  simp only [additionalReversalProfiles, List.mem_cons, List.not_mem_nil, or_false] at checked
  rcases checked with rfl | rfl | rfl | rfl
  · exact PackedProfiles.certify2442 r listed
  · exact PackedProfiles.certify3243 r listed
  · exact PackedProfiles.certify3252 r listed
  · exact PackedProfiles.certify3333 r listed

/-- Certificates for the outstanding reversal-minimal profiles would
finish detection through twelve crossings. -/
theorem detect_twelve_of_pending_profiles
    (certify : ∀ p ∈ pendingReversalProfiles, ∀ r ∈ reversalOrdersFor p,
      ∃ hints : List LoweringHint,
        hints.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r hints, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩)
    (b : Braid) (length : b.word.length ≤ 12) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  refine detect_twelve_of_remaining_profiles ?_ b length knot unit
  intro p profile r listed
  by_cases checked : p ∈ additionalReversalProfiles
  · exact certify_additional_profile checked r listed
  · have absent : additionalReversalProfiles.contains p = false :=
      Bool.eq_false_iff.mpr fun member => checked (List.contains_iff_mem.mp member)
    exact certify p (List.mem_filter.mpr ⟨profile, by simp only [absent, Bool.not_false]⟩) r listed

end Jones.TwelveCrossing
