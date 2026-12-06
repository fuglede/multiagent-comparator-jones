import Proofs.FourteenCrossingProfiles.FiveFrontier2552.Cache

namespace Jones.FourteenCrossing.FiveFrontier2552

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems112_checked :
    checkFiveStemOrders profile (exclusions ++ kept) (112, 7) = true := by
  rw [checkFiveStemOrders, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch, cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier2552
