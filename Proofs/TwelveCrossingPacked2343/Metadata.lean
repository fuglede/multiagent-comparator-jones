import Proofs.TwelveCrossingPacked2343.Data

namespace Jones.TwelveCrossing.PackedProfiles.P2343

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem hints2343 :
    entries2343.all hintsChecked = true := by
  decide +kernel

theorem replayWords2343 :
    entries2343.all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2343
