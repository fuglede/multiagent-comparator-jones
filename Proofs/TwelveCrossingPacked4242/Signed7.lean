import Proofs.TwelveCrossingPacked4242.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4242

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings6 :
    batch6.all signingsChecked = true := by
  decide +kernel

private theorem replayed6 :
    batch6.all allSigningsReplayed = true := by
  decide +kernel

theorem coverage4242Batch6 : (batch6.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_allSigningsReplayed signings6 replayed6

end Jones.TwelveCrossing.PackedProfiles.P4242
