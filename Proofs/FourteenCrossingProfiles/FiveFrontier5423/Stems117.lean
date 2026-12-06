import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Cache

namespace Jones.FourteenCrossing.FiveFrontier5423

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems117_checked :
    checkFiveStemOrders profile (exclusions ++ kept) (117, 9) = true := by
  rw [checkFiveStemOrders, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch, cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5423
