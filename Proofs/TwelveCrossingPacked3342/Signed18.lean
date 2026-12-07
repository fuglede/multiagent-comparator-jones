import Proofs.TwelveCrossingPacked3342.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings17 :
    batch17.all signingsChecked = true := by
  decide +kernel

private theorem matching17 :
    batch17.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3342Batch17 : signedCover (batch17.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings17 matching17

theorem hintsBatch17 : (batch17.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch17 : (batch17.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
