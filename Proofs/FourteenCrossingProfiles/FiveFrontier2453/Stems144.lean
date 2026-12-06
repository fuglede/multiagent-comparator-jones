import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Cache

namespace Jones.FourteenCrossing.FiveFrontier2453

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems144_checked :
    checkFiveStemOrders profile (exclusions ++ kept) (144, 12) = true := by
  rw [checkFiveStemOrders, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch, cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier2453
