import Proofs.FourteenCrossingProfiles.FiveFrontier3443.StemIndices

namespace Jones.FourteenCrossing.FiveFrontier3443

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems295_checked :
    checkFiveStemOrderIndices profile (exclusions ++ kept).toArray (295, 5)
      (stemIndices (295, 5)) = true := by
  rw [checkFiveStemOrderIndices, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch,
    cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443
