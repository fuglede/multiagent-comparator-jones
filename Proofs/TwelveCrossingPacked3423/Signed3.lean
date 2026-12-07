import Proofs.TwelveCrossingPacked3423.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3423

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem signings2 :
    batch2.all signingsChecked = true := by
  decide +kernel

private theorem matching2 :
    batch2.all unreplayedChecked = true := by
  decide +kernel

theorem coverage3423Batch2 : signedCover (batch2.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings2 matching2

end Jones.TwelveCrossing.PackedProfiles.P3423
