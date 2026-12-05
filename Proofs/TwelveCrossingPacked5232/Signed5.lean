import Proofs.TwelveCrossingPacked5232.Data

namespace Jones.TwelveCrossing.PackedProfiles.P5232

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem signings4 :
    batch4.all signingsChecked = true := by
  decide +kernel

private theorem matching4 :
    batch4.all unreplayedChecked = true := by
  decide +kernel

theorem coverage5232Batch4 : signedCover (batch4.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings4 matching4

end Jones.TwelveCrossing.PackedProfiles.P5232
