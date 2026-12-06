import Proofs.FourteenCrossingProfiles.Five3263Stem19Trace0
import Proofs.FourteenCrossingProfiles.Five3263Stem19Trace15
import Proofs.FourteenCrossingProfiles.Five3263Stem19Trace30
import Proofs.FourteenCrossingProfiles.Five3263Stem19Trace45
import Proofs.FourteenCrossingProfiles.Five3263Stem19Trace60
import Proofs.FourteenCrossingProfiles.Five3263StemCache
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five3263

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck19 : ordersFromReflectedLastSeeds 4 [3,2,6,3] (fiveStemBatch [3,2,6,3] 19 1) =
    (orders.drop 184).take 54 := by
  have split : (((lastTraces.drop 0).take 15) ++
      ((lastTraces.drop 15).take 15) ++
      ((lastTraces.drop 30).take 15) ++
      ((lastTraces.drop 45).take 15) ++
      ((lastTraces.drop 60).take 15)) = lastTraces := by decide +kernel
  have seed : fiveStemBatch [3,2,6,3] 19 1 = [[0, 0, 1, 0, 2, 1, 2, 2, 2, 2, 2]] := by
    rw [fiveStemBatch, stemTable_eq]
    decide +kernel
  rw [ordersFromReflectedLastSeeds, lastTraces_eq, seed, ← split]
  simp only [ordersFromLastTraceTable_singleton_append, stem19Trace0, stem19Trace15, stem19Trace30, stem19Trace45, stem19Trace60]
  decide +kernel

end Jones.FourteenCrossing.Five3263
