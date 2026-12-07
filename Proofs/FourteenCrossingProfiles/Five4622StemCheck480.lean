import Proofs.FourteenCrossingProfiles.Five4622OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches
import Proofs.FourteenCrossingProfiles.Five4622LastTraces

namespace Jones.FourteenCrossing.Five4622

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck480 : ordersFromReflectedLastSeeds 4 [4,6,2,2] (fiveStemBatch [4,6,2,2] 480 20) =
    (orders.drop 138).take 20 := by
  rw [ordersFromReflectedLastSeeds, lastTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.Five4622
