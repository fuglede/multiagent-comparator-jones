import Proofs.TwelveCrossingPacked3432.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3432

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings21 :
    batch21.all signingsChecked = true := by
  decide +kernel

private theorem matching21 :
    batch21.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3432Batch21 : signedCover (batch21.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings21 matching21

theorem hintsBatch21 : (batch21.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch21 : (batch21.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3432
