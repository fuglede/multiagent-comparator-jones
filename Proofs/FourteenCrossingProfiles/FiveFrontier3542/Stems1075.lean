import Proofs.FourteenCrossingProfiles.FiveFrontier3542.StemIndices

namespace Jones.FourteenCrossing.FiveFrontier3542

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems1075_checked :
    checkFiveStemOrderIndices profile (exclusions ++ kept).toArray (1075, 5)
      (stemIndices (1075, 5)) = true := by
  rw [checkFiveStemOrderIndices, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch,
    cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542
