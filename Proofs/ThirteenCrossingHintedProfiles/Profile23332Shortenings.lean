import Proofs.ThirteenCrossingHintedProfiles.Profile23332Replay0
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Replay1
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Replay2
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Replay3
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Replay4
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Replay5
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Replay6
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Replay7
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Replay8
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Replay9
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Replay10
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Replay11
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Replay12
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Replay13
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Replay14
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Replay15
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Replay16
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Reversed0
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Reversed1

namespace Jones.ThirteenCrossing.HintedProfiles

private def shortenings23332 : ShorteningTable 5 :=
  replay23332_0 ++ replay23332_1 ++ replay23332_2 ++ replay23332_3 ++ replay23332_4 ++ replay23332_5 ++ replay23332_6 ++ replay23332_7 ++ replay23332_8 ++ replay23332_9 ++ replay23332_10 ++ replay23332_11 ++ replay23332_12 ++ replay23332_13 ++ replay23332_14 ++ replay23332_15 ++ replay23332_16

private theorem shortenings23332_checked : checkDetectionReplayTable shortenings23332 = true := by
  simp only [shortenings23332, checkDetectionReplayTable_append, replay23332_0_checked,
    replay23332_1_checked,
    replay23332_2_checked,
    replay23332_3_checked,
    replay23332_4_checked,
    replay23332_5_checked,
    replay23332_6_checked,
    replay23332_7_checked,
    replay23332_8_checked,
    replay23332_9_checked,
    replay23332_10_checked,
    replay23332_11_checked,
    replay23332_12_checked,
    replay23332_13_checked,
    replay23332_14_checked,
    replay23332_15_checked,
    replay23332_16_checked, Bool.and_self]

private def reverseReplays23332 : ShorteningTable 5 :=
  reversed23332_0 ++ reversed23332_1

private theorem reverseReplays23332_checked : checkDetectionReplayTable reverseReplays23332 = true := by
  simp only [reverseReplays23332, checkDetectionReplayTable_append, reversed23332_0_checked,
    reversed23332_1_checked, Bool.and_self]

def finish23332 (w : BraidWord 5) : Bool :=
  (cyclicCancelShortens w || listedShortening shortenings23332 w) || listedShortening reverseReplays23332 w.reverse

theorem finish23332_sound (w : BraidWord 5) (accepted : finish23332 w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with direct | reversed
  · rcases Bool.or_eq_true_iff.mp direct with cancellation | listed
    · exact cyclicCancelShortens_sound w cancellation knot unit
    · exact listedDetectionReplay_sound shortenings23332 shortenings23332_checked w listed knot unit
  · exact listedReversedDetectionReplay_sound reverseReplays23332 reverseReplays23332_checked w reversed knot unit

end Jones.ThirteenCrossing.HintedProfiles
