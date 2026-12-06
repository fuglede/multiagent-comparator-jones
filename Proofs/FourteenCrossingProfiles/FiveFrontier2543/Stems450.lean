import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Cache

namespace Jones.FourteenCrossing.FiveFrontier2543

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems450_checked :
    checkFiveStemOrders profile (exclusions ++ kept) (450, 18) = true := by
  rw [checkFiveStemOrders, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch, cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier2543
