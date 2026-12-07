import Proofs.TwelveCrossingPacked3342.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings36 :
    batch36.all signingsChecked = true := by
  decide +kernel

private theorem matching36 :
    batch36.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3342Batch36 : signedCover (batch36.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings36 matching36

theorem hintsBatch36 : (batch36.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch36 : (batch36.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
