import Proofs.TwelveCrossingPacked3432.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3432

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings24 :
    batch24.all signingsChecked = true := by
  decide +kernel

private theorem matching24 :
    batch24.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3432Batch24 : signedCover (batch24.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings24 matching24

theorem hintsBatch24 : (batch24.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch24 : (batch24.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3432
