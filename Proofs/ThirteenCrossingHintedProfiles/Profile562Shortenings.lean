import Proofs.ThirteenCrossingHintedProfiles.Profile562Replay0
import Proofs.ThirteenCrossingHintedProfiles.Profile562Replay1
import Proofs.ThirteenCrossingHintedProfiles.Profile562Replay2

namespace Jones.ThirteenCrossing.HintedProfiles

private def shortenings562 : ShorteningTable 3 :=
  shortenings562_0 ++ shortenings562_1 ++ shortenings562_2

private theorem shortenings562_checked : checkShorteningTable shortenings562 = true := by
  simp only [shortenings562, checkShorteningTable_append, shortenings562_0_checked,
    shortenings562_1_checked,
    shortenings562_2_checked, Bool.and_self]

def finish562 (w : BraidWord 3) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings562 w

theorem finish562_sound (w : BraidWord 3) (accepted : finish562 w = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings562 shortenings562_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
