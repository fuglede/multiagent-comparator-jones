import Proofs.TwelveCrossingPacked4233.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4233

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings10 :
    batch10.all signingsChecked = true := by
  decide +kernel

private theorem matching10 :
    batch10.all unreplayedChecked = true := by
  decide +kernel

theorem coverage4233Batch10 : signedCover (batch10.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings10 matching10

end Jones.TwelveCrossing.PackedProfiles.P4233
