import Proofs.ThirteenCrossingHintedProfiles.Profile33232Pending

namespace Jones.ThirteenCrossing.HintedProfiles

private def linkEdits : List (BraidReduction.Edit 5) :=
  [.cycle 12, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 10]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem linkChecked :
    BraidReduction.check pending33232[3]! pending33232[1]! linkEdits = true := by
  decide +kernel

theorem pending33232Link3 :
    MarkovEquivalent ⟨5, pending33232[3]!⟩ ⟨5, pending33232[1]!⟩ :=
  BraidReduction.check_sound linkChecked

end Jones.ThirteenCrossing.HintedProfiles
