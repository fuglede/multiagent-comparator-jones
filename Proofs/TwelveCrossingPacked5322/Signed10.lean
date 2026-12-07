import Proofs.TwelveCrossingPacked5322.Data

namespace Jones.TwelveCrossing.PackedProfiles.P5322

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings9 :
    batch9.all signingsChecked = true := by
  decide +kernel

private theorem matching9 :
    batch9.all unreplayedChecked = true := by
  decide +kernel

theorem coverage5322Batch9 : signedCover (batch9.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings9 matching9

end Jones.TwelveCrossing.PackedProfiles.P5322
