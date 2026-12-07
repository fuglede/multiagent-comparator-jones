import Proofs.TwelveCrossingPacked3333.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3333

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings9 :
    batch9.all signingsChecked = true := by
  decide +kernel

private theorem matching9 :
    batch9.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3333Batch9 : signedCover (batch9.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings9 matching9

theorem hintsBatch9 : (batch9.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch9 : (batch9.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3333
