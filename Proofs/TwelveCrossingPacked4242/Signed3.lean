import Proofs.TwelveCrossingPacked4242.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4242

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem signings2 :
    batch2.all signingsChecked = true := by
  decide +kernel

private theorem replayed2 :
    batch2.all allSigningsReplayed = true := by
  decide +kernel

theorem coverage4242Batch2 : (batch2.map Prod.fst).all coverageChecked = true :=
  coverageChecked_of_allSigningsReplayed signings2 replayed2

end Jones.TwelveCrossing.PackedProfiles.P4242
