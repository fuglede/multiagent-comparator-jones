import Proofs.TwelveCrossingPacked4242.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4242

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings8 :
    batch8.all signingsChecked = true := by
  decide +kernel

private theorem replayed8 :
    batch8.all allSigningsReplayed = true := by
  decide +kernel

theorem coverage4242Batch8 : (batch8.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_allSigningsReplayed signings8 replayed8

end Jones.TwelveCrossing.PackedProfiles.P4242
