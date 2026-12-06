import Proofs.TwelveCrossingPacked3342.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings35 :
    batch35.all signingsChecked = true := by
  decide +kernel

private theorem matching35 :
    batch35.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3342Batch35 : signedCover (batch35.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings35 matching35

theorem hintsBatch35 : (batch35.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch35 : (batch35.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
