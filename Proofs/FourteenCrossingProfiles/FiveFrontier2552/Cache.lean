import Proofs.FourteenCrossingProfiles.FiveFrontier2552.CachedStemExtensions0
import Proofs.FourteenCrossingProfiles.FiveFrontier2552.CachedStemExtensions1
import Proofs.FourteenCrossingProfiles.FiveFrontier2552.CachedStemExtensions2
import Proofs.FourteenCrossingProfiles.FiveFrontier2552.CachedStemExtensions3
import Proofs.FourteenCrossingFiveFrontierBatches
import Proofs.FourteenCrossingProfiles.FiveFrontier2552.OrderInputs

namespace Jones.FourteenCrossing.FiveFrontier2552

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def initialStems : List (List Nat) := [[0, 1, 1, 1, 1, 0, 1], [0, 1, 1, 1, 0, 1, 1], [0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 1, 1, 1, 1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem initialStems_eq : maximalRunSeeds profile 2 = initialStems := by decide +kernel

def cachedStems : List (List Nat) := cachedStemExtensions0 ++ cachedStemExtensions1 ++ cachedStemExtensions2 ++ cachedStemExtensions3

def cachedTraces : List (List Bool) := [
  [true, false, true, false, false, false, false],
  [true, false, false, true, false, false, false],
  [false, true, false, true, false, false, false],
  [true, false, false, false, true, false, false],
  [false, true, false, false, true, false, false],
  [false, false, true, false, true, false, false],
  [true, false, false, false, false, true, false],
  [false, true, false, false, false, true, false],
  [false, false, true, false, false, true, false],
  [false, false, false, true, false, true, false],
  [false, true, false, false, false, false, true],
  [false, false, true, false, false, false, true],
  [false, false, false, true, false, false, true],
  [false, false, false, false, true, false, true]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cachedStems_eq : maximalRunSeedsFromTwo profile 3 = cachedStems := by
  rw [maximalRunSeedsFromTwo_three, initialStems_eq]
  simp only [initialStems, cachedStems, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc, cachedStemExtensions0_eq, cachedStemExtensions1_eq, cachedStemExtensions2_eq, cachedStemExtensions3_eq]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cachedTraces_eq : lastProjectionTraces 4 profile = cachedTraces := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier2552
