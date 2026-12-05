import Proofs.TwelveCrossingPacked4323.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4323

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem signings5 :
    batch5.all signingsChecked = true := by
  decide +kernel

private theorem matching5 :
    batch5.all unreplayedChecked = true := by
  decide +kernel

theorem coverage4323Batch5 : signedCover (batch5.map Prod.fst) :=
  signedCover_of_checkedUnreplayed signings5 matching5

end Jones.TwelveCrossing.PackedProfiles.P4323
