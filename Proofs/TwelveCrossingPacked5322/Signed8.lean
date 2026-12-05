import Proofs.TwelveCrossingPacked5322.Data

namespace Jones.TwelveCrossing.PackedProfiles.P5322

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings7 :
    batch7.all signingsChecked = true := by
  decide +kernel

private theorem matching7 :
    batch7.all unreplayedChecked = true := by
  decide +kernel

theorem coverage5322Batch7 : signedCover (batch7.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings7 matching7

end Jones.TwelveCrossing.PackedProfiles.P5322
