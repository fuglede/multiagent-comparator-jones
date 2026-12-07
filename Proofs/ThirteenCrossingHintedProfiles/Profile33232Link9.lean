import Proofs.ThirteenCrossingHintedProfiles.Profile33232Pending

namespace Jones.ThirteenCrossing.HintedProfiles

private def linkEdits : List (BraidReduction.Edit 5) :=
  [.cycle 12, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 9]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem linkChecked :
    BraidReduction.check pending33232[9]! pending33232[8]! linkEdits = true := by
  decide +kernel

theorem pending33232Link9 :
    MarkovEquivalent ⟨5, pending33232[9]!⟩ ⟨5, pending33232[8]!⟩ :=
  BraidReduction.check_sound linkChecked

end Jones.ThirteenCrossing.HintedProfiles
