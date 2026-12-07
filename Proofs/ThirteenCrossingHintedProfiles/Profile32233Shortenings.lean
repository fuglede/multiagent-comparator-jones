import Proofs.ThirteenCrossingHintedProfiles.Profile32233ReplayCheck0
import Proofs.ThirteenCrossingHintedProfiles.Profile32233ReplayCheck1
import Proofs.ThirteenCrossingHintedProfiles.Profile32233ReplayCheck2
import Proofs.ThirteenCrossingHintedProfiles.Profile32233ReplayCheck3
import Proofs.ThirteenCrossingHintedProfiles.Profile32233ReplayCheck4
import Proofs.ThirteenCrossingHintedProfiles.Profile32233ReplayCheck5

namespace Jones.ThirteenCrossing.HintedProfiles

private def replayTables32233 : List (List Nat × ShorteningTable 5) :=
  replayTables32233_0 ++ replayTables32233_1 ++ replayTables32233_2 ++ replayTables32233_3 ++ replayTables32233_4 ++ replayTables32233_5

private theorem replayTables32233_checked :
    replayTables32233.all (fun (_, table) => checkShorteningTable table) = true := by
  simp only [replayTables32233, List.all_append, replayTables32233_0_checked,
    replayTables32233_1_checked,
    replayTables32233_2_checked,
    replayTables32233_3_checked,
    replayTables32233_4_checked,
    replayTables32233_5_checked, Bool.and_self]

private def replayCodes32233 : List (List Nat × List Nat) :=
  replayCodes32233_0 ++ replayCodes32233_1 ++ replayCodes32233_2 ++ replayCodes32233_3 ++ replayCodes32233_4 ++ replayCodes32233_5

private theorem replayCodes32233_checked :
    replayTableCodes replayTables32233 =
      replayCodes32233 := by
  simp only [replayTableCodes, replayTables32233, replayCodes32233, List.map_append, replayCodes32233_0_checked,
    replayCodes32233_1_checked,
    replayCodes32233_2_checked,
    replayCodes32233_3_checked,
    replayCodes32233_4_checked,
    replayCodes32233_5_checked]

def finish32233 : List Nat → BraidWord 5 → Bool := orderReplayShortens replayCodes32233

theorem finish32233_sound (r : List Nat) (w : BraidWord 5) (accepted : finish32233 r w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ :=
  orderReplayShortens_sound replayTables32233 replayTables32233_checked
    replayCodes32233 replayCodes32233_checked r w accepted knot unit

end Jones.ThirteenCrossing.HintedProfiles
