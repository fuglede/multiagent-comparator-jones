import Proofs.TwelveCrossingPacked3342.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings32 :
    batch32.all signingsChecked = true := by
  decide +kernel

private theorem matching32 :
    batch32.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3342Batch32 : signedCover (batch32.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings32 matching32

theorem hintsBatch32 : (batch32.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch32 : (batch32.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
