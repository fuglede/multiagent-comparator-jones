import Proofs.TwelveCrossingPacked3342.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings39 :
    batch39.all signingsChecked = true := by
  decide +kernel

private theorem matching39 :
    batch39.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3342Batch39 : signedCover (batch39.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings39 matching39

theorem hintsBatch39 : (batch39.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch39 : (batch39.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
