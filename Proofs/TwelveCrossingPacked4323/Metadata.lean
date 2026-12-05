import Proofs.TwelveCrossingPacked4323.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4323

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem hints4323 :
    entries4323.all hintsChecked = true := by
  decide +kernel

theorem replayWords4323 :
    entries4323.all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P4323
