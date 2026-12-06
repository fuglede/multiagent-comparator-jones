import Proofs.FourteenCrossingProfiles.Five2372OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches
import Proofs.FourteenCrossingProfiles.Five2372LastTraces

namespace Jones.FourteenCrossing.Five2372

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck210 : ordersFromReflectedLastSeeds 4 [2,3,7,2] (fiveStemBatch [2,3,7,2] 210 7) =
    (orders.drop 76).take 19 := by
  rw [ordersFromReflectedLastSeeds, lastTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.Five2372
