import Proofs.ThirteenCrossingHintedProfiles.Profile32422ReplayCheck0
import Proofs.ThirteenCrossingHintedProfiles.Profile32422ReplayCheck1
import Proofs.ThirteenCrossingHintedProfiles.Profile32422ReplayCheck2
import Proofs.ThirteenCrossingHintedProfiles.Profile32422ReplayCheck3
import Proofs.ThirteenCrossingHintedProfiles.Profile32422ReplayCheck4
import Proofs.ThirteenCrossingHintedProfiles.Profile32422ReplayCheck5
import Proofs.ThirteenCrossingHintedProfiles.Profile32422ReplayCheck6
import Proofs.ThirteenCrossingHintedProfiles.Profile32422ReplayCheck7
import Proofs.ThirteenCrossingHintedProfiles.Profile32422ReplayCheck8

namespace Jones.ThirteenCrossing.HintedProfiles

private def replayTables32422 : List (List Nat × ShorteningTable 5) :=
  replayTables32422_0 ++ replayTables32422_1 ++ replayTables32422_2 ++ replayTables32422_3 ++ replayTables32422_4 ++ replayTables32422_5 ++ replayTables32422_6 ++ replayTables32422_7 ++ replayTables32422_8

private theorem replayTables32422_checked :
    replayTables32422.all (fun (_, table) => checkShorteningTable table) = true := by
  simp only [replayTables32422, List.all_append, replayTables32422_0_checked,
    replayTables32422_1_checked,
    replayTables32422_2_checked,
    replayTables32422_3_checked,
    replayTables32422_4_checked,
    replayTables32422_5_checked,
    replayTables32422_6_checked,
    replayTables32422_7_checked,
    replayTables32422_8_checked, Bool.and_self]

private def replayCodes32422 : List (List Nat × List Nat) :=
  replayCodes32422_0 ++ replayCodes32422_1 ++ replayCodes32422_2 ++ replayCodes32422_3 ++ replayCodes32422_4 ++ replayCodes32422_5 ++ replayCodes32422_6 ++ replayCodes32422_7 ++ replayCodes32422_8

private theorem replayCodes32422_checked :
    replayTableCodes replayTables32422 =
      replayCodes32422 := by
  simp only [replayTables32422, replayCodes32422, replayTableCodes_append, replayCodes32422_0_checked,
    replayCodes32422_1_checked,
    replayCodes32422_2_checked,
    replayCodes32422_3_checked,
    replayCodes32422_4_checked,
    replayCodes32422_5_checked,
    replayCodes32422_6_checked,
    replayCodes32422_7_checked,
    replayCodes32422_8_checked]

def finish32422 : List Nat → BraidWord 5 → Bool := orderReplayShortens replayCodes32422

theorem finish32422_sound (r : List Nat) (w : BraidWord 5) (accepted : finish32422 r w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ :=
  orderReplayShortens_sound replayTables32422 replayTables32422_checked
    replayCodes32422 replayCodes32422_checked r w accepted knot unit

end Jones.ThirteenCrossing.HintedProfiles
