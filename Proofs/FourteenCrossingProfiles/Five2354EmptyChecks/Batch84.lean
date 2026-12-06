import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five2354

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem empty84 : ordersFromReflectedLastSeeds 4 [2,3,5,4] (fiveStemBatch [2,3,5,4] 84 6) = [] := by
  decide +kernel

end Jones.FourteenCrossing.Five2354
