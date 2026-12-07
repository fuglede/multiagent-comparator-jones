import Proofs.TwelveCrossingPacked5322.Data

namespace Jones.TwelveCrossing.PackedProfiles.P5322

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem hints5322 :
    entries5322.all hintsChecked = true := by
  decide +kernel

theorem replayWords5322 :
    entries5322.all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P5322
