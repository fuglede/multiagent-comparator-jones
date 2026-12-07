import Proofs.TwelveCrossingPacked2262.Data

namespace Jones.TwelveCrossing.PackedProfiles.P2262

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem signings3 :
    batch3.all signingsChecked = true := by
  decide +kernel

private theorem matching3 :
    batch3.all unreplayedChecked = true := by
  decide +kernel

theorem coverage2262Batch3 : signedCover (batch3.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings3 matching3

end Jones.TwelveCrossing.PackedProfiles.P2262
