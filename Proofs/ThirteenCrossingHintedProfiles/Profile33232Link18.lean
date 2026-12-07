import Proofs.ThirteenCrossingHintedProfiles.Profile33232Pending

namespace Jones.ThirteenCrossing.HintedProfiles

private def linkEdits : List (BraidReduction.Edit 5) :=
  [.cycle 12, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
    .cycle 8]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem linkChecked :
    BraidReduction.check pending33232[18]! pending33232[16]! linkEdits = true := by
  decide +kernel

theorem pending33232Link18 :
    MarkovEquivalent ⟨5, pending33232[18]!⟩ ⟨5, pending33232[16]!⟩ :=
  BraidReduction.check_sound linkChecked

end Jones.ThirteenCrossing.HintedProfiles
