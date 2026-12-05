import Proofs.TwelveCrossingPacked3342.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings12 :
    batch12.all signingsChecked = true := by
  decide +kernel

private theorem matching12 :
    batch12.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3342Batch12 : signedCover (batch12.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings12 matching12

theorem hintsBatch12 : (batch12.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch12 : (batch12.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
