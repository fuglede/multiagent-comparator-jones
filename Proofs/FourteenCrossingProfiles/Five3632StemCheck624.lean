import Proofs.FourteenCrossingProfiles.Five3632OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches
import Proofs.FourteenCrossingProfiles.Five3632LastTraces

namespace Jones.FourteenCrossing.Five3632

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck624 : ordersFromReflectedLastSeeds 4 [3,6,3,2] (fiveStemBatch [3,6,3,2] 624 16) =
    (orders.drop 137).take 8 := by
  rw [ordersFromReflectedLastSeeds, lastTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.Five3632
