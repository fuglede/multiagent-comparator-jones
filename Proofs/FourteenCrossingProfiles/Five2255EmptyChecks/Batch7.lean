import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five2255

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem empty7 : ordersFromReflectedLastSeeds 4 [2,2,5,5] (fiveStemBatch [2,2,5,5] 7 3) = [] := by
  decide +kernel

end Jones.FourteenCrossing.Five2255
