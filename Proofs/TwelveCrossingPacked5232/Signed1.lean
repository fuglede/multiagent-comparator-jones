import Proofs.TwelveCrossingPacked5232.Data

namespace Jones.TwelveCrossing.PackedProfiles.P5232

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem signings0 :
    batch0.all signingsChecked = true := by
  decide +kernel

private theorem matching0 :
    batch0.all unreplayedChecked = true := by
  decide +kernel

theorem coverage5232Batch0 : signedCover (batch0.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings0 matching0

end Jones.TwelveCrossing.PackedProfiles.P5232
