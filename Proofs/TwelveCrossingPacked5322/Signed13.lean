import Proofs.TwelveCrossingPacked5322.Data

namespace Jones.TwelveCrossing.PackedProfiles.P5322

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings12 :
    batch12.all signingsChecked = true := by
  decide +kernel

private theorem matching12 :
    batch12.all unreplayedChecked = true := by
  decide +kernel

theorem coverage5322Batch12 : signedCover (batch12.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings12 matching12

end Jones.TwelveCrossing.PackedProfiles.P5322
