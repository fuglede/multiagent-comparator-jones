import Proofs.TwelveCrossingPacked2622.Data

namespace Jones.TwelveCrossing.PackedProfiles.P2622

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem hints2622 :
    entries2622.all hintsChecked = true := by
  decide +kernel

theorem replayWords2622 :
    entries2622.all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2622
