import Proofs.FourteenCrossingProfiles.FiveFrontier3542.CachedStemExtensions0
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.CachedStemExtensions1
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.CachedStemExtensions2
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.CachedStemExtensions3
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.CachedStemExtensions4
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.CachedStemExtensions5
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.CachedStemExtensions6
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.CachedStemExtensions7
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.CachedStemExtensions8
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.CachedStemExtensions9
import Proofs.FourteenCrossingFiveFrontierBatches
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.OrderInputs

namespace Jones.FourteenCrossing.FiveFrontier3542

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def initialStems : List (List Nat) := [[0, 1, 1, 1, 0, 1, 0, 1], [0, 1, 1, 0, 1, 1, 0, 1], [0, 1, 0, 1, 1, 1, 0, 1], [0, 0, 1, 1, 1, 1, 0, 1], [0, 1, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 1, 0, 1, 1], [0, 0, 1, 1, 1, 0, 1, 1], [0, 1, 0, 1, 0, 1, 1, 1], [0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 1, 1, 1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem initialStems_eq : maximalRunSeeds profile 2 = initialStems := by decide +kernel

def cachedStems : List (List Nat) := cachedStemExtensions0 ++ cachedStemExtensions1 ++ cachedStemExtensions2 ++ cachedStemExtensions3 ++ cachedStemExtensions4 ++ cachedStemExtensions5 ++ cachedStemExtensions6 ++ cachedStemExtensions7 ++ cachedStemExtensions8 ++ cachedStemExtensions9

def cachedTraces : List (List Bool) := [
  [true, false, true, false, false, false],
  [true, false, false, true, false, false],
  [false, true, false, true, false, false],
  [true, false, false, false, true, false],
  [false, true, false, false, true, false],
  [false, false, true, false, true, false],
  [false, true, false, false, false, true],
  [false, false, true, false, false, true],
  [false, false, false, true, false, true]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cachedStems_eq : maximalRunSeedsFromTwo profile 3 = cachedStems := by
  rw [maximalRunSeedsFromTwo_three, initialStems_eq]
  simp only [initialStems, cachedStems, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc, cachedStemExtensions0_eq, cachedStemExtensions1_eq, cachedStemExtensions2_eq, cachedStemExtensions3_eq, cachedStemExtensions4_eq, cachedStemExtensions5_eq, cachedStemExtensions6_eq, cachedStemExtensions7_eq, cachedStemExtensions8_eq, cachedStemExtensions9_eq]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cachedTraces_eq : lastProjectionTraces 4 profile = cachedTraces := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542
