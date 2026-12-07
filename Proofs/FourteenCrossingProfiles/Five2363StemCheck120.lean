import Proofs.FourteenCrossingProfiles.Five2363OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches
import Proofs.FourteenCrossingProfiles.Five2363LastTraces

namespace Jones.FourteenCrossing.Five2363

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck120 : ordersFromReflectedLastSeeds 4 [2,3,6,3] (fiveStemBatch [2,3,6,3] 120 4) =
    (orders.drop 17).take 0 := by
  rw [ordersFromReflectedLastSeeds, lastTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.Five2363
