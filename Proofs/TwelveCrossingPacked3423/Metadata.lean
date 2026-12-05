import Proofs.TwelveCrossingPacked3423.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3423

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem hints3423 :
    entries3423.all hintsChecked = true := by
  decide +kernel

theorem replayWords3423 :
    entries3423.all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3423
