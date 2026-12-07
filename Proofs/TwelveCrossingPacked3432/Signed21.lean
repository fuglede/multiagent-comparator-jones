import Proofs.TwelveCrossingPacked3432.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3432

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings20 :
    batch20.all signingsChecked = true := by
  decide +kernel

private theorem matching20 :
    batch20.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3432Batch20 : signedCover (batch20.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings20 matching20

theorem hintsBatch20 : (batch20.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch20 : (batch20.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3432
