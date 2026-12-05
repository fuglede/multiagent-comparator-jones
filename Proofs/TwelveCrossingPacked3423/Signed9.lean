import Proofs.TwelveCrossingPacked3423.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3423

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings8 :
    batch8.all signingsChecked = true := by
  decide +kernel

private theorem matching8 :
    batch8.all coverageCheckedWithSignings = true := by
  decide +kernel

theorem coverage3423Batch8 : (batch8.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_checkedSignings signings8 matching8

end Jones.TwelveCrossing.PackedProfiles.P3423
