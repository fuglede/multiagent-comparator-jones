import Proofs.ThirteenCrossingHintedProfiles.Profile24322Replay0
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Replay1
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Replay2
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Replay3
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Replay4
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Replay5

namespace Jones.ThirteenCrossing.HintedProfiles

private def shortenings24322 : ShorteningTable 5 :=
  replay24322_0 ++ replay24322_1 ++ replay24322_2 ++ replay24322_3 ++ replay24322_4 ++ replay24322_5

private theorem shortenings24322_checked : checkDetectionReplayTable shortenings24322 = true := by
  simp only [shortenings24322, checkDetectionReplayTable_append, replay24322_0_checked,
    replay24322_1_checked,
    replay24322_2_checked,
    replay24322_3_checked,
    replay24322_4_checked,
    replay24322_5_checked, Bool.and_self]

def finish24322 (w : BraidWord 5) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings24322 w

theorem finish24322_sound (w : BraidWord 5) (accepted : finish24322 w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedDetectionReplay_sound shortenings24322 shortenings24322_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
