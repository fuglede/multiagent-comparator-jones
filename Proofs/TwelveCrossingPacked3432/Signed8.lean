import Proofs.TwelveCrossingPacked3432.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3432

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings7 :
    batch7.all signingsChecked = true := by
  decide +kernel

private theorem matching7 :
    batch7.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3432Batch7 : signedCover (batch7.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings7 matching7

theorem hintsBatch7 : (batch7.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch7 : (batch7.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3432
