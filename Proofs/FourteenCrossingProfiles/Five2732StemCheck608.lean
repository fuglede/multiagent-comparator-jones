import Proofs.FourteenCrossingProfiles.Five2732OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches
import Proofs.FourteenCrossingProfiles.Five2732LastTraces

namespace Jones.FourteenCrossing.Five2732

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck608 : ordersFromReflectedLastSeeds 4 [2,7,3,2] (fiveStemBatch [2,7,3,2] 608 12) =
    (orders.drop 26).take 17 := by
  rw [ordersFromReflectedLastSeeds, lastTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.Five2732
