import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay0
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay1
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay2
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay3
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay4
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay5
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay6
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay7
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay8
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay9
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay10
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay11
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay12
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay13
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay14
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay15
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay16
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay17
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay18
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Replay19
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Reversed0

namespace Jones.ThirteenCrossing.HintedProfiles

private def shortenings42223 : ShorteningTable 5 :=
  replay42223_0 ++ replay42223_1 ++ replay42223_2 ++ replay42223_3 ++ replay42223_4 ++ replay42223_5 ++ replay42223_6 ++ replay42223_7 ++ replay42223_8 ++ replay42223_9 ++ replay42223_10 ++ replay42223_11 ++ replay42223_12 ++ replay42223_13 ++ replay42223_14 ++ replay42223_15 ++ replay42223_16 ++ replay42223_17 ++ replay42223_18 ++ replay42223_19

private theorem shortenings42223_checked : checkDetectionReplayTable shortenings42223 = true := by
  simp only [shortenings42223, checkDetectionReplayTable_append, replay42223_0_checked,
    replay42223_1_checked,
    replay42223_2_checked,
    replay42223_3_checked,
    replay42223_4_checked,
    replay42223_5_checked,
    replay42223_6_checked,
    replay42223_7_checked,
    replay42223_8_checked,
    replay42223_9_checked,
    replay42223_10_checked,
    replay42223_11_checked,
    replay42223_12_checked,
    replay42223_13_checked,
    replay42223_14_checked,
    replay42223_15_checked,
    replay42223_16_checked,
    replay42223_17_checked,
    replay42223_18_checked,
    replay42223_19_checked, Bool.and_self]

private def reverseReplays42223 : ShorteningTable 5 :=
  reversed42223_0

private theorem reverseReplays42223_checked : checkDetectionReplayTable reverseReplays42223 = true := by
  exact reversed42223_0_checked

def finish42223 (w : BraidWord 5) : Bool :=
  (cyclicCancelShortens w || listedShortening shortenings42223 w) || listedShortening reverseReplays42223 w.reverse

theorem finish42223_sound (w : BraidWord 5) (accepted : finish42223 w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with direct | reversed
  · rcases Bool.or_eq_true_iff.mp direct with cancellation | listed
    · exact cyclicCancelShortens_sound w cancellation knot unit
    · exact listedDetectionReplay_sound shortenings42223 shortenings42223_checked w listed knot unit
  · exact listedReversedDetectionReplay_sound reverseReplays42223 reverseReplays42223_checked w reversed knot unit

end Jones.ThirteenCrossing.HintedProfiles
