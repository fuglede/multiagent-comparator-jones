import Proofs.FourteenCrossingProfiles.FiveFrontier5342.StemIndices

namespace Jones.FourteenCrossing.FiveFrontier5342

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems147_checked :
    checkFiveStemOrderIndices profile (exclusions ++ kept).toArray (147, 7)
      (stemIndices (147, 7)) = true := by
  rw [checkFiveStemOrderIndices, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch,
    cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5342
