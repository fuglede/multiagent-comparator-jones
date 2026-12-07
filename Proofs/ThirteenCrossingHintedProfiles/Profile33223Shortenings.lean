import Proofs.ThirteenCrossingHintedProfiles.Profile33223Replay0
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Replay1
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Replay2
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Replay3
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Replay4
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Replay5
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Replay6
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Replay7
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Replay8
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Replay9
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Replay10
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Replay11
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Replay12

namespace Jones.ThirteenCrossing.HintedProfiles

private def shortenings33223 : ShorteningTable 5 :=
  replay33223_0 ++ replay33223_1 ++ replay33223_2 ++ replay33223_3 ++ replay33223_4 ++ replay33223_5 ++ replay33223_6 ++ replay33223_7 ++ replay33223_8 ++ replay33223_9 ++ replay33223_10 ++ replay33223_11 ++ replay33223_12

private theorem shortenings33223_checked : checkDetectionReplayTable shortenings33223 = true := by
  simp only [shortenings33223, checkDetectionReplayTable_append, replay33223_0_checked,
    replay33223_1_checked,
    replay33223_2_checked,
    replay33223_3_checked,
    replay33223_4_checked,
    replay33223_5_checked,
    replay33223_6_checked,
    replay33223_7_checked,
    replay33223_8_checked,
    replay33223_9_checked,
    replay33223_10_checked,
    replay33223_11_checked,
    replay33223_12_checked, Bool.and_self]

def finish33223 (w : BraidWord 5) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings33223 w

theorem finish33223_sound (w : BraidWord 5) (accepted : finish33223 w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedDetectionReplay_sound shortenings33223 shortenings33223_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
