import Proofs.TwelveCrossingPacked3432.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3432

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings23 :
    batch23.all signingsChecked = true := by
  decide +kernel

private theorem matching23 :
    batch23.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3432Batch23 : signedCover (batch23.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings23 matching23

theorem hintsBatch23 : (batch23.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch23 : (batch23.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3432
