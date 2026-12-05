import Proofs.TwelveCrossingPacked2352.Data

namespace Jones.TwelveCrossing.PackedProfiles.P2352

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings1 :
    batch1.all signingsChecked = true := by
  decide +kernel

private theorem matching1 :
    batch1.all unreplayedChecked = true := by
  decide +kernel

theorem coverage2352Batch1 : signedCover (batch1.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings1 matching1

theorem hintsBatch1 : (batch1.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch1 : (batch1.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2352
