import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five2264

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem empty13 : ordersFromReflectedLastSeeds 4 [2,2,6,4] (fiveStemBatch [2,2,6,4] 13 1) = [] := by
  decide +kernel

end Jones.FourteenCrossing.Five2264
