import Proofs.FourteenCrossingProfiles.Five2822OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five2822

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck112 : ordersFromReflectedLastSeeds 4 [2,8,2,2] (fiveStemBatch [2,8,2,2] 112 28) =
    (orders.drop 0).take 0 := by decide +kernel

end Jones.FourteenCrossing.Five2822
