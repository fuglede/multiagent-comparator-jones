import Proofs.TwelveCrossingPacked2622.Data

namespace Jones.TwelveCrossing.PackedProfiles.P2622

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem signings3 :
    batch3.all signingsChecked = true := by
  decide +kernel

private theorem matching3 :
    batch3.all coverageCheckedWithSignings = true := by
  decide +kernel

theorem coverage2622Batch3 : (batch3.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_checkedSignings signings3 matching3

end Jones.TwelveCrossing.PackedProfiles.P2622
