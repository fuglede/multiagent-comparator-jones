import Proofs.TwelveCrossingPacked3432.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3432

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings18 :
    batch18.all signingsChecked = true := by
  decide +kernel

private theorem matching18 :
    batch18.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3432Batch18 : signedCover (batch18.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings18 matching18

theorem hintsBatch18 : (batch18.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch18 : (batch18.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3432
