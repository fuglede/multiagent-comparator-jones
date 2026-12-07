import Proofs.TwelveCrossingPacked3432.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3432

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings14 :
    batch14.all signingsChecked = true := by
  decide +kernel

private theorem matching14 :
    batch14.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3432Batch14 : signedCover (batch14.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings14 matching14

theorem hintsBatch14 : (batch14.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch14 : (batch14.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3432
