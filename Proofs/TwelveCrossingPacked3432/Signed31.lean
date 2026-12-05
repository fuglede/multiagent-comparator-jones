import Proofs.TwelveCrossingPacked3432.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3432

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings30 :
    batch30.all signingsChecked = true := by
  decide +kernel

private theorem matching30 :
    batch30.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3432Batch30 : signedCover (batch30.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings30 matching30

theorem hintsBatch30 : (batch30.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch30 : (batch30.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3432
