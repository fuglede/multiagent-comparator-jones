import Proofs.TwelveCrossingPacked5322.Data

namespace Jones.TwelveCrossing.PackedProfiles.P5322

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings8 :
    batch8.all signingsChecked = true := by
  decide +kernel

private theorem matching8 :
    batch8.all unreplayedChecked = true := by
  decide +kernel

theorem coverage5322Batch8 : signedCover (batch8.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings8 matching8

end Jones.TwelveCrossing.PackedProfiles.P5322
