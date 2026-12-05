import Proofs.TwelveCrossingPacked4233.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4233

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem hints4233 :
    entries4233.all hintsChecked = true := by
  decide +kernel

theorem replayWords4233 :
    entries4233.all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P4233
