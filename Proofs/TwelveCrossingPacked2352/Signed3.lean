import Proofs.TwelveCrossingPacked2352.Data

namespace Jones.TwelveCrossing.PackedProfiles.P2352

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings2 :
    batch2.all signingsChecked = true := by
  decide +kernel

private theorem matching2 :
    batch2.all unreplayedChecked = true := by
  decide +kernel

theorem coverage2352Batch2 : signedCover (batch2.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings2 matching2

theorem hintsBatch2 : (batch2.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch2 : (batch2.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2352
