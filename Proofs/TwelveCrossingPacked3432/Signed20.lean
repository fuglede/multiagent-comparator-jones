import Proofs.TwelveCrossingPacked3432.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3432

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings19 :
    batch19.all signingsChecked = true := by
  decide +kernel

private theorem matching19 :
    batch19.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3432Batch19 : signedCover (batch19.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings19 matching19

theorem hintsBatch19 : (batch19.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch19 : (batch19.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3432
