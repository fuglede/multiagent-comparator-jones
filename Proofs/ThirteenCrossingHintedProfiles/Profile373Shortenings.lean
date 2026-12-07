import Proofs.ThirteenCrossingHintedProfiles.Profile373Replay0
import Proofs.ThirteenCrossingHintedProfiles.Profile373Replay1
import Proofs.ThirteenCrossingHintedProfiles.Profile373Replay2
import Proofs.ThirteenCrossingHintedProfiles.Profile373Replay3
import Proofs.ThirteenCrossingHintedProfiles.Profile373Replay4
import Proofs.ThirteenCrossingHintedProfiles.Profile373Replay5
import Proofs.ThirteenCrossingHintedProfiles.Profile373Replay6
import Proofs.ThirteenCrossingHintedProfiles.Profile373Replay7
import Proofs.ThirteenCrossingHintedProfiles.Profile373Replay8
import Proofs.ThirteenCrossingHintedProfiles.Profile373Replay9
import Proofs.ThirteenCrossingHintedProfiles.Profile373Replay10
import Proofs.ThirteenCrossingHintedProfiles.Profile373Replay11
import Proofs.ThirteenCrossingHintedProfiles.Profile373Replay12
import Proofs.ThirteenCrossingHintedProfiles.Profile373Replay13
import Proofs.ThirteenCrossingHintedProfiles.Profile373Replay14
import Proofs.ThirteenCrossingHintedProfiles.Profile373Replay15
import Proofs.ThirteenCrossingHintedProfiles.Profile373Replay16
import Proofs.ThirteenCrossingHintedProfiles.Profile373Replay17

namespace Jones.ThirteenCrossing.HintedProfiles

private def shortenings373 : ShorteningTable 3 :=
  shortenings373_0 ++ shortenings373_1 ++ shortenings373_2 ++ shortenings373_3 ++ shortenings373_4 ++ shortenings373_5 ++ shortenings373_6 ++ shortenings373_7 ++ shortenings373_8 ++ shortenings373_9 ++ shortenings373_10 ++ shortenings373_11 ++ shortenings373_12 ++ shortenings373_13 ++ shortenings373_14 ++ shortenings373_15 ++ shortenings373_16 ++ shortenings373_17

private theorem shortenings373_checked : checkDetectionReplayTable shortenings373 = true := by
  simp only [shortenings373, checkDetectionReplayTable_append, shortenings373_0_checked,
    shortenings373_1_checked,
    shortenings373_2_checked,
    shortenings373_3_checked,
    shortenings373_4_checked,
    shortenings373_5_checked,
    shortenings373_6_checked,
    shortenings373_7_checked,
    shortenings373_8_checked,
    shortenings373_9_checked,
    shortenings373_10_checked,
    shortenings373_11_checked,
    shortenings373_12_checked,
    shortenings373_13_checked,
    shortenings373_14_checked,
    shortenings373_15_checked,
    shortenings373_16_checked,
    shortenings373_17_checked, Bool.and_self]

def finish373 (w : BraidWord 3) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings373 w

theorem finish373_sound (w : BraidWord 3) (accepted : finish373 w = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedDetectionReplay_sound shortenings373 shortenings373_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
