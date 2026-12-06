import Proofs.FourteenCrossingProfiles.Five6422OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five6422

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck187 : ordersFromReflectedLastSeeds 4 [6,4,2,2] (fiveStemBatch [6,4,2,2] 187 11) =
    (orders.drop 73).take 4 := by decide +kernel

end Jones.FourteenCrossing.Five6422
