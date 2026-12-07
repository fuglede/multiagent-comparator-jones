import Proofs.TwelveCrossingRemainingProfiles

namespace Jones.TwelveCrossing

/-- The Jones polynomial detects the unknot among knot closures of braid words
of length at most twelve, at any width. -/
theorem detects_for_word_length_le_twelve (b : Braid) (length : b.word.length ≤ 12)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  refine detect_twelve_of_remaining_profiles ?_ b length knot unit
  intro p member
  rw [remainingReversalProfiles_eq_nil] at member
  exact False.elim (List.not_mem_nil member)

end Jones.TwelveCrossing
