import Proofs.TwelveCrossingPacked4242.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4242

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings0 :
    batch0.all signingsChecked = true := by
  decide +kernel

private theorem replayed0 :
    batch0.all allSigningsReplayed = true := by
  decide +kernel

theorem coverage4242Batch0 : (batch0.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_allSigningsReplayed signings0 replayed0

end Jones.TwelveCrossing.PackedProfiles.P4242
