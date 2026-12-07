import Proofs.FourteenCrossingProfiles.Five4424OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five4424

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck24 : ordersFromReflectedLastSeeds 4 [4,4,2,4] (fiveStemBatch [4,4,2,4] 24 12) =
    (orders.drop 0).take 0 := by decide +kernel

end Jones.FourteenCrossing.Five4424
