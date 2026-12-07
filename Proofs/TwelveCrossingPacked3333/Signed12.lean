import Proofs.TwelveCrossingPacked3333.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3333

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings11 :
    batch11.all signingsChecked = true := by
  decide +kernel

private theorem matching11 :
    batch11.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3333Batch11 : signedCover (batch11.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings11 matching11

theorem hintsBatch11 : (batch11.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch11 : (batch11.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3333
