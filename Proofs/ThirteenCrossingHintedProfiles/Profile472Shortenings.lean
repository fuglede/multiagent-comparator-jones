import Proofs.ThirteenCrossingHintedProfiles.Profile472Replay0
import Proofs.ThirteenCrossingHintedProfiles.Profile472Replay1
import Proofs.ThirteenCrossingHintedProfiles.Profile472Replay2
import Proofs.ThirteenCrossingHintedProfiles.Profile472Replay3
import Proofs.ThirteenCrossingHintedProfiles.Profile472Replay4
import Proofs.ThirteenCrossingHintedProfiles.Profile472Replay5

namespace Jones.ThirteenCrossing.HintedProfiles

private def shortenings472 : ShorteningTable 3 :=
  shortenings472_0 ++ shortenings472_1 ++ shortenings472_2 ++ shortenings472_3 ++ shortenings472_4 ++ shortenings472_5

private theorem shortenings472_checked : checkShorteningTable shortenings472 = true := by
  simp only [shortenings472, checkShorteningTable_append, shortenings472_0_checked,
    shortenings472_1_checked,
    shortenings472_2_checked,
    shortenings472_3_checked,
    shortenings472_4_checked,
    shortenings472_5_checked, Bool.and_self]

def finish472 (w : BraidWord 3) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings472 w

theorem finish472_sound (w : BraidWord 3) (accepted : finish472 w = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings472 shortenings472_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
