import Proofs.TwelveCrossingPacked5322.Data

namespace Jones.TwelveCrossing.PackedProfiles.P5322

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings11 :
    batch11.all signingsChecked = true := by
  decide +kernel

private theorem matching11 :
    batch11.all unreplayedChecked = true := by
  decide +kernel

theorem coverage5322Batch11 : signedCover (batch11.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings11 matching11

end Jones.TwelveCrossing.PackedProfiles.P5322
