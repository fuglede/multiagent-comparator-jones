import Proofs.TwelveCrossingPacked5232.Data

namespace Jones.TwelveCrossing.PackedProfiles.P5232

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings1 :
    batch1.all signingsChecked = true := by
  decide +kernel

private theorem matching1 :
    batch1.all coverageCheckedWithSignings = true := by
  decide +kernel

theorem coverage5232Batch1 : (batch1.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_checkedSignings signings1 matching1

end Jones.TwelveCrossing.PackedProfiles.P5232
