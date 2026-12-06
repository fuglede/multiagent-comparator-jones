import Proofs.FourteenCrossingProfiles.Five2282OrderInputs
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five2282

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck34 : ordersFromReflectedLastSeeds 4 [2,2,8,2] (fiveStemBatch [2,2,8,2] 34 1) =
    (orders.drop 33).take 9 := by
  have stem : fiveStemBatch [2,2,8,2] 34 1 = [[0,1,0,2,1,2,2,2,2,2,2,2]] := by decide +kernel
  rw [stem]
  decide +kernel

end Jones.FourteenCrossing.Five2282
