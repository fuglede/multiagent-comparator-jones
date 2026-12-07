import Proofs.FourteenCrossingProfiles.Five2732OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches
import Proofs.FourteenCrossingProfiles.Five2732LastTraces

namespace Jones.FourteenCrossing.Five2732

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck652 : ordersFromReflectedLastSeeds 4 [2,7,3,2] (fiveStemBatch [2,7,3,2] 652 12) =
    (orders.drop 89).take 16 := by
  rw [ordersFromReflectedLastSeeds, lastTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.Five2732
