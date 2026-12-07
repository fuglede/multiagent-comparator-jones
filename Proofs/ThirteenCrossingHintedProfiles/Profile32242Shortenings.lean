import Proofs.ThirteenCrossingHintedProfiles.Profile32242ReplayCheck0
import Proofs.ThirteenCrossingHintedProfiles.Profile32242ReplayCheck1
import Proofs.ThirteenCrossingHintedProfiles.Profile32242ReplayCheck2
import Proofs.ThirteenCrossingHintedProfiles.Profile32242ReplayCheck3
import Proofs.ThirteenCrossingHintedProfiles.Profile32242ReplayCheck4
import Proofs.ThirteenCrossingHintedProfiles.Profile32242ReplayCheck5
import Proofs.ThirteenCrossingHintedProfiles.Profile32242ReplayCheck6
import Proofs.ThirteenCrossingHintedProfiles.Profile32242ReplayCheck7

namespace Jones.ThirteenCrossing.HintedProfiles

private def replayTables32242 : List (List Nat × ShorteningTable 5) :=
  replayTables32242_0 ++ replayTables32242_1 ++ replayTables32242_2 ++ replayTables32242_3 ++ replayTables32242_4 ++ replayTables32242_5 ++ replayTables32242_6 ++ replayTables32242_7

private theorem replayTables32242_checked :
    replayTables32242.all (fun (_, table) => checkShorteningTable table) = true := by
  simp only [replayTables32242, List.all_append, replayTables32242_0_checked,
    replayTables32242_1_checked,
    replayTables32242_2_checked,
    replayTables32242_3_checked,
    replayTables32242_4_checked,
    replayTables32242_5_checked,
    replayTables32242_6_checked,
    replayTables32242_7_checked, Bool.and_self]

private def replayCodes32242 : List (List Nat × List Nat) :=
  replayCodes32242_0 ++ replayCodes32242_1 ++ replayCodes32242_2 ++ replayCodes32242_3 ++ replayCodes32242_4 ++ replayCodes32242_5 ++ replayCodes32242_6 ++ replayCodes32242_7

private theorem replayCodes32242_checked :
    replayTableCodes replayTables32242 =
      replayCodes32242 := by
  simp only [replayTables32242, replayCodes32242, replayTableCodes_append, replayCodes32242_0_checked,
    replayCodes32242_1_checked,
    replayCodes32242_2_checked,
    replayCodes32242_3_checked,
    replayCodes32242_4_checked,
    replayCodes32242_5_checked,
    replayCodes32242_6_checked,
    replayCodes32242_7_checked]

def finish32242 : List Nat → BraidWord 5 → Bool := orderReplayShortens replayCodes32242

theorem finish32242_sound (r : List Nat) (w : BraidWord 5) (accepted : finish32242 r w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ :=
  orderReplayShortens_sound replayTables32242 replayTables32242_checked
    replayCodes32242 replayCodes32242_checked r w accepted knot unit

end Jones.ThirteenCrossing.HintedProfiles
