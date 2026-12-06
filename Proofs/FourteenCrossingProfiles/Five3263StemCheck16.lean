import Proofs.FourteenCrossingProfiles.Five3263Stem16Trace0
import Proofs.FourteenCrossingProfiles.Five3263Stem16Trace15
import Proofs.FourteenCrossingProfiles.Five3263Stem16Trace30
import Proofs.FourteenCrossingProfiles.Five3263Stem16Trace45
import Proofs.FourteenCrossingProfiles.Five3263Stem16Trace60
import Proofs.FourteenCrossingProfiles.Five3263StemCache
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five3263

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck16 : ordersFromReflectedLastSeeds 4 [3,2,6,3] (fiveStemBatch [3,2,6,3] 16 1) =
    (orders.drop 109).take 55 := by
  have split : (((lastTraces.drop 0).take 15) ++
      ((lastTraces.drop 15).take 15) ++
      ((lastTraces.drop 30).take 15) ++
      ((lastTraces.drop 45).take 15) ++
      ((lastTraces.drop 60).take 15)) = lastTraces := by decide +kernel
  have seed : fiveStemBatch [3,2,6,3] 16 1 = [[0, 0, 1, 0, 2, 2, 2, 1, 2, 2, 2]] := by
    rw [fiveStemBatch, stemTable_eq]
    decide +kernel
  rw [ordersFromReflectedLastSeeds, lastTraces_eq, seed, ← split]
  simp only [ordersFromLastTraceTable_singleton_append, stem16Trace0, stem16Trace15, stem16Trace30, stem16Trace45, stem16Trace60]
  decide +kernel

end Jones.FourteenCrossing.Five3263
