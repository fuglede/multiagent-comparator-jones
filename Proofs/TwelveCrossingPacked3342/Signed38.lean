import Proofs.TwelveCrossingPacked3342.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings37 :
    batch37.all signingsChecked = true := by
  decide +kernel

private theorem matching37 :
    batch37.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3342Batch37 : signedCover (batch37.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings37 matching37

theorem hintsBatch37 : (batch37.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch37 : (batch37.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
