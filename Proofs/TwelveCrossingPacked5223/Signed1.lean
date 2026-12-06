import Proofs.TwelveCrossingPacked5223.Data

namespace Jones.TwelveCrossing.PackedProfiles.P5223

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem signings0 :
    batch0.all signingsChecked = true := by
  decide +kernel

private theorem matching0 :
    batch0.all coverageCheckedWithSignings = true := by
  decide +kernel

theorem coverage5223Batch0 : (batch0.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_checkedSignings signings0 matching0

end Jones.TwelveCrossing.PackedProfiles.P5223
