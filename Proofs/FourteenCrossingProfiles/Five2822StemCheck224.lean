import Proofs.FourteenCrossingProfiles.Five2822OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five2822

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck224 : ordersFromReflectedLastSeeds 4 [2,8,2,2] (fiveStemBatch [2,8,2,2] 224 5) =
    (orders.drop 0).take 2 := by decide +kernel

end Jones.FourteenCrossing.Five2822
