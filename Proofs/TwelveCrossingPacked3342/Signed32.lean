import Proofs.TwelveCrossingPacked3342.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings31 :
    batch31.all signingsChecked = true := by
  decide +kernel

private theorem matching31 :
    batch31.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3342Batch31 : signedCover (batch31.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings31 matching31

theorem hintsBatch31 : (batch31.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch31 : (batch31.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
