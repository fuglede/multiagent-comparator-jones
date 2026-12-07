import Proofs.TwelveCrossingPacked5322.Data

namespace Jones.TwelveCrossing.PackedProfiles.P5322

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings3 :
    batch3.all signingsChecked = true := by
  decide +kernel

private theorem matching3 :
    batch3.all unreplayedChecked = true := by
  decide +kernel

theorem coverage5322Batch3 : signedCover (batch3.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings3 matching3

end Jones.TwelveCrossing.PackedProfiles.P5322
