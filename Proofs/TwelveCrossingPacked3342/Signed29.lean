import Proofs.TwelveCrossingPacked3342.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings28 :
    batch28.all signingsChecked = true := by
  decide +kernel

private theorem matching28 :
    batch28.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3342Batch28 : signedCover (batch28.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings28 matching28

theorem hintsBatch28 : (batch28.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch28 : (batch28.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
