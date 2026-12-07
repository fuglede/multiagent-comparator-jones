import Proofs.TwelveCrossingPacked3342.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings25 :
    batch25.all signingsChecked = true := by
  decide +kernel

private theorem matching25 :
    batch25.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3342Batch25 : signedCover (batch25.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings25 matching25

theorem hintsBatch25 : (batch25.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch25 : (batch25.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
