import Proofs.ThirteenCrossingHintedProfiles.Profile463Replay0
import Proofs.ThirteenCrossingHintedProfiles.Profile463Replay1
import Proofs.ThirteenCrossingHintedProfiles.Profile463Replay2
import Proofs.ThirteenCrossingHintedProfiles.Profile463Replay3
import Proofs.ThirteenCrossingHintedProfiles.Profile463Replay4

namespace Jones.ThirteenCrossing.HintedProfiles

private def shortenings463 : ShorteningTable 3 :=
  shortenings463_0 ++ shortenings463_1 ++ shortenings463_2 ++ shortenings463_3 ++ shortenings463_4

private theorem shortenings463_checked : checkShorteningTable shortenings463 = true := by
  simp only [shortenings463, checkShorteningTable_append, shortenings463_0_checked,
    shortenings463_1_checked,
    shortenings463_2_checked,
    shortenings463_3_checked,
    shortenings463_4_checked, Bool.and_self]

def finish463 (w : BraidWord 3) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings463 w

theorem finish463_sound (w : BraidWord 3) (accepted : finish463 w = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings463 shortenings463_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
