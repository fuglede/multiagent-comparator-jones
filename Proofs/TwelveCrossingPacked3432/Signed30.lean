import Proofs.TwelveCrossingPacked3432.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3432

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings29 :
    batch29.all signingsChecked = true := by
  decide +kernel

private theorem matching29 :
    batch29.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3432Batch29 : signedCover (batch29.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings29 matching29

theorem hintsBatch29 : (batch29.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch29 : (batch29.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3432
