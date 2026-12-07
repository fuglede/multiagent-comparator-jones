import Proofs.TwelveCrossingPacked2442.Data

namespace Jones.TwelveCrossing.PackedProfiles.P2442

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings16 :
    batch16.all signingsChecked = true := by
  decide +kernel

private theorem matching16 :
    batch16.all unreplayedChecked = true := by
  decide +kernel

theorem coverage2442Batch16 : signedCover (batch16.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings16 matching16

theorem hintsBatch16 : (batch16.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch16 : (batch16.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2442
