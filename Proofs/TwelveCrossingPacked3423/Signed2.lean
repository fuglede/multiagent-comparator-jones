import Proofs.TwelveCrossingPacked3423.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3423

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings1 :
    batch1.all signingsChecked = true := by
  decide +kernel

private theorem matching1 :
    batch1.all coverageCheckedWithSignings = true := by
  decide +kernel

theorem coverage3423Batch1 : (batch1.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_checkedSignings signings1 matching1

end Jones.TwelveCrossing.PackedProfiles.P3423
