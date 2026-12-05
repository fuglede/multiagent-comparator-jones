import Proofs.TwelveCrossingPacked2262.Data

namespace Jones.TwelveCrossing.PackedProfiles.P2262

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem signings6 :
    batch6.all signingsChecked = true := by
  decide +kernel

private theorem matching6 :
    batch6.all unreplayedChecked = true := by
  decide +kernel

theorem coverage2262Batch6 : signedCover (batch6.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings6 matching6

end Jones.TwelveCrossing.PackedProfiles.P2262
