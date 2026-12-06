import Proofs.ThirteenCrossingHintedProfiles.Profile34222Replay0
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Replay1
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Replay2
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Replay3
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Replay4
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Replay5
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Replay6
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Replay7
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Replay8
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Replay9
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Replay10
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Replay11
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Replay12

namespace Jones.ThirteenCrossing.HintedProfiles

private def shortenings34222 : ShorteningTable 5 :=
  replay34222_0 ++ replay34222_1 ++ replay34222_2 ++ replay34222_3 ++ replay34222_4 ++ replay34222_5 ++ replay34222_6 ++ replay34222_7 ++ replay34222_8 ++ replay34222_9 ++ replay34222_10 ++ replay34222_11 ++ replay34222_12

private theorem shortenings34222_checked : checkDetectionReplayTable shortenings34222 = true := by
  simp only [shortenings34222, checkDetectionReplayTable_append, replay34222_0_checked,
    replay34222_1_checked,
    replay34222_2_checked,
    replay34222_3_checked,
    replay34222_4_checked,
    replay34222_5_checked,
    replay34222_6_checked,
    replay34222_7_checked,
    replay34222_8_checked,
    replay34222_9_checked,
    replay34222_10_checked,
    replay34222_11_checked,
    replay34222_12_checked, Bool.and_self]

def finish34222 (w : BraidWord 5) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings34222 w

theorem finish34222_sound (w : BraidWord 5) (accepted : finish34222 w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedDetectionReplay_sound shortenings34222 shortenings34222_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
