import Proofs.FourteenCrossingProfiles.Five2363OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches
import Proofs.FourteenCrossingProfiles.Five2363LastTraces

namespace Jones.FourteenCrossing.Five2363

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck118 : ordersFromReflectedLastSeeds 4 [2,3,6,3] (fiveStemBatch [2,3,6,3] 118 2) =
    (orders.drop 4).take 13 := by
  rw [ordersFromReflectedLastSeeds, lastTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.Five2363
