import Proofs.TwelveCrossingPacked4242.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4242

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings11 :
    batch11.all signingsChecked = true := by
  decide +kernel

private theorem matching11 :
    batch11.all coverageCheckedWithSignings = true := by
  decide +kernel

theorem coverage4242Batch11 : (batch11.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_checkedSignings signings11 matching11

end Jones.TwelveCrossing.PackedProfiles.P4242
