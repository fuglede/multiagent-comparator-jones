import Proofs.ThirteenCrossingHintedProfiles.Profile32422ReplayData

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replayTables32422_2_checked :
    replayTables32422_2.all (fun (_, table) => checkShorteningTable table) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem replayCodes32422_2_checked :
    replayTableCodes replayTables32422_2 =
      replayCodes32422_2 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
