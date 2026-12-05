import Proofs.TwelveCrossingPacked2343.Data

namespace Jones.TwelveCrossing.PackedProfiles.P2343

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem signings1 :
    batch1.all signingsChecked = true := by
  decide +kernel

private theorem matching1 :
    batch1.all coverageCheckedWithSignings = true := by
  decide +kernel

theorem coverage2343Batch1 : (batch1.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_checkedSignings signings1 matching1

end Jones.TwelveCrossing.PackedProfiles.P2343
