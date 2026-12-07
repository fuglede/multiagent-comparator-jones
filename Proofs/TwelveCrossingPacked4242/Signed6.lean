import Proofs.TwelveCrossingPacked4242.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4242

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings5 :
    batch5.all signingsChecked = true := by
  decide +kernel

private theorem replayed5 :
    batch5.all allSigningsReplayed = true := by
  decide +kernel

theorem coverage4242Batch5 : (batch5.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_allSigningsReplayed signings5 replayed5

end Jones.TwelveCrossing.PackedProfiles.P4242
