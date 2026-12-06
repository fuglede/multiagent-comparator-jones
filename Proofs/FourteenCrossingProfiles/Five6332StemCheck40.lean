import Proofs.FourteenCrossingProfiles.Five6332OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five6332

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck40 : ordersFromReflectedLastSeeds 4 [6,3,3,2] (fiveStemBatch [6,3,3,2] 40 10) =
    (orders.drop 10).take 3 := by decide +kernel

end Jones.FourteenCrossing.Five6332
