import Proofs.TwelveCrossingPacked2253.Data

namespace Jones.TwelveCrossing.PackedProfiles.P2253

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem hints2253 :
    entries2253.all hintsChecked = true := by
  decide +kernel

theorem replayWords2253 :
    entries2253.all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2253
