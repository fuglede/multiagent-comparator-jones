import Proofs.FourteenCrossingProfiles.Five4244OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five4244

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck16 : ordersFromReflectedLastSeeds 4 [4,2,4,4] (fiveStemBatch [4,2,4,4] 16 1) =
    (orders.drop 50).take 28 := by decide +kernel

end Jones.FourteenCrossing.Five4244
