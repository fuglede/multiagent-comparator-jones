import Proofs.FourteenCrossingProfiles.Five4523OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five4523

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck108 : ordersFromReflectedLastSeeds 4 [4,5,2,3] (fiveStemBatch [4,5,2,3] 108 12) =
    (orders.drop 23).take 10 := by decide +kernel

end Jones.FourteenCrossing.Five4523
