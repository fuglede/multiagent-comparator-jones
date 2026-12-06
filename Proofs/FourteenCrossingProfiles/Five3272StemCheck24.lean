import Proofs.FourteenCrossingProfiles.Five3272OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches
import Proofs.FourteenCrossingProfiles.Five3272LastTraces

namespace Jones.FourteenCrossing.Five3272

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck24 : ordersFromReflectedLastSeeds 4 [3,2,7,2] (fiveStemBatch [3,2,7,2] 24 3) =
    (orders.drop 117).take 34 := by
  rw [ordersFromReflectedLastSeeds, lastTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.Five3272
