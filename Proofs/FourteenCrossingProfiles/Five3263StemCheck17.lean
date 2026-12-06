import Proofs.FourteenCrossingProfiles.Five3263Stem17Trace0
import Proofs.FourteenCrossingProfiles.Five3263Stem17Trace15
import Proofs.FourteenCrossingProfiles.Five3263Stem17Trace30
import Proofs.FourteenCrossingProfiles.Five3263Stem17Trace45
import Proofs.FourteenCrossingProfiles.Five3263Stem17Trace60
import Proofs.FourteenCrossingProfiles.Five3263StemCache
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five3263

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck17 : ordersFromReflectedLastSeeds 4 [3,2,6,3] (fiveStemBatch [3,2,6,3] 17 1) =
    (orders.drop 164).take 12 := by
  have split : (((lastTraces.drop 0).take 15) ++
      ((lastTraces.drop 15).take 15) ++
      ((lastTraces.drop 30).take 15) ++
      ((lastTraces.drop 45).take 15) ++
      ((lastTraces.drop 60).take 15)) = lastTraces := by decide +kernel
  have seed : fiveStemBatch [3,2,6,3] 17 1 = [[0, 0, 2, 1, 0, 2, 1, 2, 2, 2, 2]] := by
    rw [fiveStemBatch, stemTable_eq]
    decide +kernel
  rw [ordersFromReflectedLastSeeds, lastTraces_eq, seed, ← split]
  simp only [ordersFromLastTraceTable_singleton_append, stem17Trace0, stem17Trace15, stem17Trace30, stem17Trace45, stem17Trace60]
  decide +kernel

end Jones.FourteenCrossing.Five3263
