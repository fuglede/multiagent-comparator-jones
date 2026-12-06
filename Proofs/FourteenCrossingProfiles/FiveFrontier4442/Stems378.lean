import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Cache

namespace Jones.FourteenCrossing.FiveFrontier4442

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems378_checked :
    checkFiveStemOrders profile (exclusions ++ kept) (378, 7) = true := by
  rw [checkFiveStemOrders, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch, cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4442
