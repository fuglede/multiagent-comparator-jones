import Proofs.TwelveCrossingPacked4242.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4242

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings9 :
    batch9.all signingsChecked = true := by
  decide +kernel

private theorem matching9 :
    batch9.all coverageCheckedWithSignings = true := by
  decide +kernel

theorem coverage4242Batch9 : (batch9.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_checkedSignings signings9 matching9

end Jones.TwelveCrossing.PackedProfiles.P4242
