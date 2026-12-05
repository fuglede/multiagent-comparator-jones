import Proofs.TwelveCrossingPacked2262.Data

namespace Jones.TwelveCrossing.PackedProfiles.P2262

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem hints2262 :
    entries2262.all hintsChecked = true := by
  decide +kernel

theorem replayWords2262 :
    entries2262.all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2262
