import Proofs.TwelveCrossingPacked3342.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings34 :
    batch34.all signingsChecked = true := by
  decide +kernel

private theorem matching34 :
    batch34.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3342Batch34 : signedCover (batch34.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings34 matching34

theorem hintsBatch34 : (batch34.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch34 : (batch34.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
