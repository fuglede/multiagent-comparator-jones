import Proofs.TwelveCrossingPacked3342.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings22 :
    batch22.all signingsChecked = true := by
  decide +kernel

private theorem matching22 :
    batch22.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3342Batch22 : signedCover (batch22.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings22 matching22

theorem hintsBatch22 : (batch22.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch22 : (batch22.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
