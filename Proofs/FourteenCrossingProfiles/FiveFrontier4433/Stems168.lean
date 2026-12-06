import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Cache

namespace Jones.FourteenCrossing.FiveFrontier4433

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems168_checked :
    checkFiveStemOrders profile (exclusions ++ kept) (168, 7) = true := by
  rw [checkFiveStemOrders, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch, cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4433
