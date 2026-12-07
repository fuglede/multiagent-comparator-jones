import Proofs.TwelveCrossingPacked4233.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4233

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings13 :
    batch13.all signingsChecked = true := by
  decide +kernel

private theorem matching13 :
    batch13.all unreplayedChecked = true := by
  decide +kernel

theorem coverage4233Batch13 : signedCover (batch13.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings13 matching13

end Jones.TwelveCrossing.PackedProfiles.P4233
