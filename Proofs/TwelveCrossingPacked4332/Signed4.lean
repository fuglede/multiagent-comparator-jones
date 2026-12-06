import Proofs.TwelveCrossingPacked4332.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4332

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings3 :
    batch3.all signingsChecked = true := by
  decide +kernel

private theorem matching3 :
    batch3.all unreplayedChecked = true := by
  decide +kernel

theorem coverage4332Batch3 : signedCover (batch3.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings3 matching3

theorem hintsBatch3 : (batch3.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch3 : (batch3.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P4332
