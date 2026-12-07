import Proofs.TwelveCrossingPacked3432.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3432

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings0 :
    batch0.all signingsChecked = true := by
  decide +kernel

private theorem matching0 :
    batch0.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3432Batch0 : signedCover (batch0.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings0 matching0

theorem hintsBatch0 : (batch0.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch0 : (batch0.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3432
