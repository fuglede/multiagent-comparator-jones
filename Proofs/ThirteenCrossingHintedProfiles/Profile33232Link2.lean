import Proofs.ThirteenCrossingHintedProfiles.Profile33232Pending

namespace Jones.ThirteenCrossing.HintedProfiles

private def linkEdits : List (BraidReduction.Edit 5) :=
  [.cycle 12, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 9, .exposeCycle 1,
    .exposeCycle 1, .exposeCycle 1, .cycle 10]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem linkChecked :
    BraidReduction.check pending33232[2]! pending33232[0]! linkEdits = true := by
  decide +kernel

theorem pending33232Link2 :
    MarkovEquivalent ⟨5, pending33232[2]!⟩ ⟨5, pending33232[0]!⟩ :=
  BraidReduction.check_sound linkChecked

end Jones.ThirteenCrossing.HintedProfiles
