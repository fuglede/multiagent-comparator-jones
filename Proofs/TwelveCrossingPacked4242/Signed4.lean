import Proofs.TwelveCrossingPacked4242.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4242

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings3 :
    batch3.all signingsChecked = true := by
  decide +kernel

private theorem replayed3 :
    batch3.all allSigningsReplayed = true := by
  decide +kernel

theorem coverage4242Batch3 : (batch3.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_allSigningsReplayed signings3 replayed3

end Jones.TwelveCrossing.PackedProfiles.P4242
