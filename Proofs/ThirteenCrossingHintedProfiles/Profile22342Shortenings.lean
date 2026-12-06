import Proofs.ThirteenCrossingHintedProfiles.Profile22342Replay0
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Replay1
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Replay2
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Replay3
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Replay4
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Replay5
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Replay6
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Replay7
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Replay8
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Replay9
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Replay10
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Replay11
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Replay12
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Replay13
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Replay14
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Replay15
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Reversed0

namespace Jones.ThirteenCrossing.HintedProfiles

private def shortenings22342 : ShorteningTable 5 :=
  replay22342_0 ++ replay22342_1 ++ replay22342_2 ++ replay22342_3 ++ replay22342_4 ++ replay22342_5 ++ replay22342_6 ++ replay22342_7 ++ replay22342_8 ++ replay22342_9 ++ replay22342_10 ++ replay22342_11 ++ replay22342_12 ++ replay22342_13 ++ replay22342_14 ++ replay22342_15

private theorem shortenings22342_checked : checkDetectionReplayTable shortenings22342 = true := by
  simp only [shortenings22342, checkDetectionReplayTable_append, replay22342_0_checked,
    replay22342_1_checked,
    replay22342_2_checked,
    replay22342_3_checked,
    replay22342_4_checked,
    replay22342_5_checked,
    replay22342_6_checked,
    replay22342_7_checked,
    replay22342_8_checked,
    replay22342_9_checked,
    replay22342_10_checked,
    replay22342_11_checked,
    replay22342_12_checked,
    replay22342_13_checked,
    replay22342_14_checked,
    replay22342_15_checked, Bool.and_self]

private def reverseReplays22342 : ShorteningTable 5 :=
  reversed22342_0

private theorem reverseReplays22342_checked : checkDetectionReplayTable reverseReplays22342 = true := by
  exact reversed22342_0_checked

def finish22342 (w : BraidWord 5) : Bool :=
  (cyclicCancelShortens w || listedShortening shortenings22342 w) || listedShortening reverseReplays22342 w.reverse

theorem finish22342_sound (w : BraidWord 5) (accepted : finish22342 w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with direct | reversed
  · rcases Bool.or_eq_true_iff.mp direct with cancellation | listed
    · exact cyclicCancelShortens_sound w cancellation knot unit
    · exact listedDetectionReplay_sound shortenings22342 shortenings22342_checked w listed knot unit
  · exact listedReversedDetectionReplay_sound reverseReplays22342 reverseReplays22342_checked w reversed knot unit

end Jones.ThirteenCrossing.HintedProfiles
