import Proofs.TwelveCrossingPacked5232.Data

namespace Jones.TwelveCrossing.PackedProfiles.P5232

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem signings6 :
    batch6.all signingsChecked = true := by
  decide +kernel

private theorem matching6 :
    batch6.all unreplayedChecked = true := by
  decide +kernel

theorem coverage5232Batch6 : signedCover (batch6.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings6 matching6

end Jones.TwelveCrossing.PackedProfiles.P5232
