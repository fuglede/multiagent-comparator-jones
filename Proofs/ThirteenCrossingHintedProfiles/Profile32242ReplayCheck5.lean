import Proofs.ThirteenCrossingHintedProfiles.Profile32242ReplayData

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replayTables32242_5_checked :
    replayTables32242_5.all (fun (_, table) => checkShorteningTable table) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem replayCodes32242_5_checked :
    replayTableCodes replayTables32242_5 =
      replayCodes32242_5 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
