import Proofs.TwelveCrossingPacked3522.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3522

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings13 :
    batch13.all signingsChecked = true := by
  decide +kernel

private theorem matching13 :
    batch13.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3522Batch13 : signedCover (batch13.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings13 matching13

theorem hintsBatch13 : (batch13.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch13 : (batch13.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3522
