import Proofs.ThirteenCrossingHintedProfiles.Profile32233ReplayData

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replayTables32233_0_checked :
    replayTables32233_0.all (fun (_, table) => checkShorteningTable table) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem replayCodes32233_0_checked :
    replayTables32233_0.map (fun (r,table) => (r,table.map (fun entry => replayWordCode entry.1))) =
      replayCodes32233_0 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
