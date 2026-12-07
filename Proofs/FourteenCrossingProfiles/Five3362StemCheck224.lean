import Proofs.FourteenCrossingProfiles.Five3362OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches
import Proofs.FourteenCrossingProfiles.Five3362LastTraces

namespace Jones.FourteenCrossing.Five3362

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck224 : ordersFromReflectedLastSeeds 4 [3,3,6,2] (fiveStemBatch [3,3,6,2] 224 8) =
    (orders.drop 801).take 12 := by
  rw [ordersFromReflectedLastSeeds, lastTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.Five3362
