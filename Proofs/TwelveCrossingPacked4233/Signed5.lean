import Proofs.TwelveCrossingPacked4233.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4233

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings4 :
    batch4.all signingsChecked = true := by
  decide +kernel

private theorem matching4 :
    batch4.all unreplayedChecked = true := by
  decide +kernel

theorem coverage4233Batch4 : signedCover (batch4.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings4 matching4

end Jones.TwelveCrossing.PackedProfiles.P4233
