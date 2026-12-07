import Proofs.TwelveCrossingPacked3342.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings26 :
    batch26.all signingsChecked = true := by
  decide +kernel

private theorem matching26 :
    batch26.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3342Batch26 : signedCover (batch26.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings26 matching26

theorem hintsBatch26 : (batch26.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch26 : (batch26.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
