import Proofs.TwelveCrossingPacked2622.Data

namespace Jones.TwelveCrossing.PackedProfiles.P2622

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem signings4 :
    batch4.all signingsChecked = true := by
  decide +kernel

private theorem matching4 :
    batch4.all coverageCheckedWithSignings = true := by
  decide +kernel

theorem coverage2622Batch4 : (batch4.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_checkedSignings signings4 matching4

end Jones.TwelveCrossing.PackedProfiles.P2622
