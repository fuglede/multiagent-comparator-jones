import Proofs.FourteenCrossingProfiles.Five2642OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches
import Proofs.FourteenCrossingProfiles.Five2642LastTraces

namespace Jones.FourteenCrossing.Five2642

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck720 : ordersFromReflectedLastSeeds 4 [2,6,4,2] (fiveStemBatch [2,6,4,2] 720 12) =
    (orders.drop 68).take 0 := by
  rw [ordersFromReflectedLastSeeds, lastTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.Five2642
