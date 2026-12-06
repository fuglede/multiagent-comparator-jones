import Proofs.ThirteenCrossingRepresentativeChecks
import Proofs.ThirteenCrossingHintedProfiles.Profile33232FinalReplay0
import Proofs.ThirteenCrossingHintedProfiles.Profile33232FinalReplay1
import Proofs.ThirteenCrossingHintedProfiles.Profile33232FinalReplay6
import Proofs.ThirteenCrossingHintedProfiles.Profile33232FinalReplay8
import Proofs.ThirteenCrossingHintedProfiles.Profile33232FinalReplay10

/-! Jones detection for braid words of length at most thirteen. -/

namespace Jones.ThirteenCrossing

open HintedProfiles

private theorem pendingRepresentatives_unknotted (w : BraidWord 5)
    (listed : w ∈ pendingThirteenCrossingRepresentatives) : IsUnknot ⟨5,w⟩ := by
  obtain ⟨_, knot, unit⟩ := pendingRepresentative_checked w listed
  simp only [pendingThirteenCrossingRepresentatives, List.mem_cons, List.mem_nil_iff, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · exact pending33232_unknotted0 knot unit
  · exact pending33232_unknotted1 knot unit
  · exact pending33232_unknotted6 knot unit
  · exact pending33232_unknotted8 knot unit
  · exact pending33232_unknotted10 knot unit

/-- The normalized Jones polynomial detects the unknot for braid words with at most thirteen crossings. -/
theorem detects_for_word_length_le_thirteen (b : Braid) (length : b.word.length ≤ 13)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b :=
  detects_thirteen_iff_pending_representatives.mpr pendingRepresentatives_unknotted b length knot unit

end Jones.ThirteenCrossing
