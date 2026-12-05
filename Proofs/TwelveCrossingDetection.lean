import Proofs.TwelveCrossingAdditionalProfiles
import Proofs.TwelveCrossingPacked3432
import Proofs.TwelveCrossingPacked3522

namespace Jones.TwelveCrossing

/-- A knot closure with at most twelve crossings and unit Jones coefficients
is Markov equivalent to the unknot. -/
theorem detects_for_word_length_le_twelve
    (b : Braid) (length : b.word.length ≤ 12) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  refine detect_twelve_of_pending_profiles ?_ b length knot unit
  intro p profile r listed
  rw [pendingReversalProfiles_eq] at profile
  simp only [List.mem_cons, List.not_mem_nil, or_false] at profile
  rcases profile with rfl | rfl
  · exact PackedProfiles.certify3522 r listed
  · exact PackedProfiles.certify3432 r listed

end Jones.TwelveCrossing
