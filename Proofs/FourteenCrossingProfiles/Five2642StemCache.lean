import Proofs.FourteenCrossingProfiles.Five2642StemPart0
import Proofs.FourteenCrossingProfiles.Five2642StemPart1
import Proofs.FourteenCrossingProfiles.Five2642StemPart2
import Proofs.FourteenCrossingProfiles.Five2642StemPart3
import Proofs.FourteenCrossingProfiles.Five2642StemPart4

/-! Verify the complete stem cache in batches of two-generator stems. -/

namespace Jones.FourteenCrossing.Five2642

open ThirteenCrossing

private theorem initialStems : maximalRunSeeds [2,6,4,2] 2 = [[0, 1, 1, 1, 1, 1, 0, 1], [0, 1, 1, 1, 1, 0, 1, 1], [0, 1, 1, 1, 0, 1, 1, 1], [0, 1, 1, 0, 1, 1, 1, 1], [0, 1, 0, 1, 1, 1, 1, 1]] := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemTable_eq : maximalRunSeedsFromTwo [2,6,4,2] 3 = stemTable := by
  rw [maximalRunSeedsFromTwo_three, initialStems]
  simp only [List.flatMap_cons, List.flatMap_nil, threeStemPart0, threeStemPart1, threeStemPart2, threeStemPart3, threeStemPart4]
  decide +kernel

end Jones.FourteenCrossing.Five2642
