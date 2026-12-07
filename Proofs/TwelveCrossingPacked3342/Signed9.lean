import Proofs.TwelveCrossingPacked3342.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings8 :
    batch8.all signingsChecked = true := by
  decide +kernel

private theorem matching8 :
    batch8.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3342Batch8 : signedCover (batch8.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings8 matching8

theorem hintsBatch8 : (batch8.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch8 : (batch8.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
