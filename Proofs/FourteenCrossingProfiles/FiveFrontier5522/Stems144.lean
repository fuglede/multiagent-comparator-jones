import Proofs.FourteenCrossingProfiles.FiveFrontier5522.StemIndices

namespace Jones.FourteenCrossing.FiveFrontier5522

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems144_checked :
    checkFiveStemOrderIndices profile (exclusions ++ kept).toArray (144, 18)
      (stemIndices (144, 18)) = true := by
  rw [checkFiveStemOrderIndices, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch,
    cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5522
