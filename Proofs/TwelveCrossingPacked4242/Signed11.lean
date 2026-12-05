import Proofs.TwelveCrossingPacked4242.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4242

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings10 :
    batch10.all signingsChecked = true := by
  decide +kernel

private theorem replayed10 :
    batch10.all allSigningsReplayed = true := by
  decide +kernel

theorem coverage4242Batch10 : (batch10.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_allSigningsReplayed signings10 replayed10

end Jones.TwelveCrossing.PackedProfiles.P4242
