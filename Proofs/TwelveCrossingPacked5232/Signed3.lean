import Proofs.TwelveCrossingPacked5232.Data

namespace Jones.TwelveCrossing.PackedProfiles.P5232

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings2 :
    batch2.all signingsChecked = true := by
  decide +kernel

private theorem matching2 :
    batch2.all coverageCheckedWithSignings = true := by
  decide +kernel

theorem coverage5232Batch2 : (batch2.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_checkedSignings signings2 matching2

end Jones.TwelveCrossing.PackedProfiles.P5232
