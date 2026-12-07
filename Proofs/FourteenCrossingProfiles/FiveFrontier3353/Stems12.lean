import Proofs.FourteenCrossingProfiles.FiveFrontier3353.StemIndices

namespace Jones.FourteenCrossing.FiveFrontier3353

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems12_checked :
    checkFiveStemOrderIndices profile (exclusions ++ kept).toArray (12, 4)
      (stemIndices (12, 4)) = true := by
  rw [checkFiveStemOrderIndices, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch,
    cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353
