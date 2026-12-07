import Proofs.TwelveCrossingPacked3342.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings33 :
    batch33.all signingsChecked = true := by
  decide +kernel

private theorem matching33 :
    batch33.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3342Batch33 : signedCover (batch33.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings33 matching33

theorem hintsBatch33 : (batch33.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch33 : (batch33.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
