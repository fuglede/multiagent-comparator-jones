import Proofs.ThirteenCrossingHintedProfiles.Profile553Replay0
import Proofs.ThirteenCrossingHintedProfiles.Profile553Replay1
import Proofs.ThirteenCrossingHintedProfiles.Profile553Replay2
import Proofs.ThirteenCrossingHintedProfiles.Profile553Replay3
import Proofs.ThirteenCrossingHintedProfiles.Profile553Replay4

namespace Jones.ThirteenCrossing.HintedProfiles

private def shortenings553 : ShorteningTable 3 :=
  shortenings553_0 ++ shortenings553_1 ++ shortenings553_2 ++ shortenings553_3 ++ shortenings553_4

private theorem shortenings553_checked : checkShorteningTable shortenings553 = true := by
  simp only [shortenings553, checkShorteningTable_append, shortenings553_0_checked,
    shortenings553_1_checked,
    shortenings553_2_checked,
    shortenings553_3_checked,
    shortenings553_4_checked, Bool.and_self]

def finish553 (w : BraidWord 3) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings553 w

theorem finish553_sound (w : BraidWord 3) (accepted : finish553 w = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings553 shortenings553_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
