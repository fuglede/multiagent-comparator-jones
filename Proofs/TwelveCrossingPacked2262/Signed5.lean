import Proofs.TwelveCrossingPacked2262.Data

namespace Jones.TwelveCrossing.PackedProfiles.P2262

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem signings4 :
    batch4.all signingsChecked = true := by
  decide +kernel

private theorem matching4 :
    batch4.all unreplayedChecked = true := by
  decide +kernel

theorem coverage2262Batch4 : signedCover (batch4.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings4 matching4

end Jones.TwelveCrossing.PackedProfiles.P2262
