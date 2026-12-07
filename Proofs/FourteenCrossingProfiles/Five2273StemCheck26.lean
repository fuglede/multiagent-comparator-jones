import Proofs.FourteenCrossingProfiles.Five2273OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches
import Proofs.FourteenCrossingProfiles.Five2273LastTraces

namespace Jones.FourteenCrossing.Five2273

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck26 : ordersFromReflectedLastSeeds 4 [2,2,7,3] (fiveStemBatch [2,2,7,3] 26 2) =
    (orders.drop 33).take 9 := by
  rw [ordersFromReflectedLastSeeds, lastTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.Five2273
