import Proofs.TwelveCrossingPacked3342.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings38 :
    batch38.all signingsChecked = true := by
  decide +kernel

private theorem matching38 :
    batch38.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3342Batch38 : signedCover (batch38.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings38 matching38

theorem hintsBatch38 : (batch38.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch38 : (batch38.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
