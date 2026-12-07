import Proofs.TwelveCrossingPacked2442.Data

namespace Jones.TwelveCrossing.PackedProfiles.P2442

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings5 :
    batch5.all signingsChecked = true := by
  decide +kernel

private theorem matching5 :
    batch5.all unreplayedChecked = true := by
  decide +kernel

theorem coverage2442Batch5 : signedCover (batch5.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings5 matching5

theorem hintsBatch5 : (batch5.map Prod.fst).all hintsChecked = true := by
  decide +kernel

theorem replayBatch5 : (batch5.map Prod.fst).all replayWordsChecked = true := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2442
