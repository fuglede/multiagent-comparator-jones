import Proofs.FourteenCrossingProfiles.Five4235OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five4235

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck0 : ordersFromReflectedLastSeeds 4 [4,2,3,5] (fiveStemBatch [4,2,3,5] 0 2) =
    (orders.drop 0).take 0 := by decide +kernel

end Jones.FourteenCrossing.Five4235
