import Proofs.FourteenCrossingProfiles.Five4262OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches
import Proofs.FourteenCrossingProfiles.Five4262LastTraces

namespace Jones.FourteenCrossing.Five4262

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck36 : ordersFromReflectedLastSeeds 4 [4,2,6,2] (fiveStemBatch [4,2,6,2] 36 4) =
    (orders.drop 69).take 45 := by
  rw [ordersFromReflectedLastSeeds, lastTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.Five4262
