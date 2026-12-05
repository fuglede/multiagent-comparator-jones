import Proofs.TwelveCrossingPacked3423.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3423

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings5 :
    batch5.all signingsChecked = true := by
  decide +kernel

private theorem matching5 :
    batch5.all coverageCheckedWithSignings = true := by
  decide +kernel

theorem coverage3423Batch5 : (batch5.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_checkedSignings signings5 matching5

end Jones.TwelveCrossing.PackedProfiles.P3423
