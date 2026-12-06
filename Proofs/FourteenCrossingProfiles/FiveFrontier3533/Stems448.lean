import Proofs.FourteenCrossingProfiles.FiveFrontier3533.StemIndices

namespace Jones.FourteenCrossing.FiveFrontier3533

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems448_checked :
    checkFiveStemOrderIndices profile (exclusions ++ kept).toArray (448, 7)
      (stemIndices (448, 7)) = true := by
  rw [checkFiveStemOrderIndices, ThirteenCrossing.ordersFromReflectedLastSeeds, fiveStemBatch,
    cachedStems_eq, cachedTraces_eq]
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3533
