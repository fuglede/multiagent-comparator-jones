import Proofs.FourteenCrossingProfiles.Five3263OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches
import Proofs.FourteenCrossingProfiles.Five3263LastTraces

namespace Jones.FourteenCrossing.Five3263

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck10 : ordersFromReflectedLastSeeds 4 [3,2,6,3] (fiveStemBatch [3,2,6,3] 10 2) =
    (orders.drop 68).take 8 := by
  rw [ordersFromReflectedLastSeeds, lastTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.Five3263
