import Proofs.TwelveCrossingPacked5232.Data

namespace Jones.TwelveCrossing.PackedProfiles.P5232

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem signings1 :
    batch1.all signingsChecked = true := by
  decide +kernel

private theorem matching1 :
    batch1.all unreplayedChecked = true := by
  decide +kernel

theorem coverage5232Batch1 : signedCover (batch1.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings1 matching1

end Jones.TwelveCrossing.PackedProfiles.P5232
