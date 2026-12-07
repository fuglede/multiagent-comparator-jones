import Proofs.TwelveCrossingPacked3243.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3243

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings4 :
    batch4.all signingsChecked = true := by
  decide +kernel

private theorem matching4 :
    batch4.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3243Batch4 : signedCover (batch4.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings4 matching4

theorem hintsBatch4 : (batch4.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch4 : (batch4.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3243
