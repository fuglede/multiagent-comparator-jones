import Proofs.TwelveCrossingPacked3432.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3432

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings27 :
    batch27.all signingsChecked = true := by
  decide +kernel

private theorem matching27 :
    batch27.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3432Batch27 : signedCover (batch27.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings27 matching27

theorem hintsBatch27 : (batch27.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch27 : (batch27.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3432
