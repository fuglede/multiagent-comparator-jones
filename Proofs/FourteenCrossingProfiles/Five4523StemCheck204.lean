import Proofs.FourteenCrossingProfiles.Five4523OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five4523

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck204 : ordersFromReflectedLastSeeds 4 [4,5,2,3] (fiveStemBatch [4,5,2,3] 204 12) =
    (orders.drop 82).take 19 := by decide +kernel

end Jones.FourteenCrossing.Five4523
