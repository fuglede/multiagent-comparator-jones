import Proofs.FourteenCrossingProfiles.Five2822OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five2822

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck229 : ordersFromReflectedLastSeeds 4 [2,8,2,2] (fiveStemBatch [2,8,2,2] 229 2) =
    (orders.drop 2).take 4 := by decide +kernel

end Jones.FourteenCrossing.Five2822
