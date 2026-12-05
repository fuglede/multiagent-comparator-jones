import Proofs.TwelveCrossingPacked3432.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3432

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings15 :
    batch15.all signingsChecked = true := by
  decide +kernel

private theorem matching15 :
    batch15.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3432Batch15 : signedCover (batch15.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings15 matching15

theorem hintsBatch15 : (batch15.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch15 : (batch15.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3432
