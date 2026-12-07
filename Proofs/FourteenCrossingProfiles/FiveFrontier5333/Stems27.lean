import Proofs.FourteenCrossingProfiles.FiveFrontier5333.StemIndices

namespace Jones.FourteenCrossing.FiveFrontier5333

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems27_checked :
    checkFiveStemOrderIndices profile (exclusions ++ kept).toArray (27, 9)
      (stemIndices (27, 9)) = true := by
  rw [checkFiveStemOrderIndices, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch,
    cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5333
