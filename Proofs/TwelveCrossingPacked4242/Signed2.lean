import Proofs.TwelveCrossingPacked4242.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4242

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings1 :
    batch1.all signingsChecked = true := by
  decide +kernel

private theorem replayed1 :
    batch1.all allSigningsReplayed = true := by
  decide +kernel

theorem coverage4242Batch1 : (batch1.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_allSigningsReplayed signings1 replayed1

end Jones.TwelveCrossing.PackedProfiles.P4242
