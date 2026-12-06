import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order15InputCheck
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order15Slice0
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order15Slice10
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order15Slice20
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order15Slice30
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order15Slice40
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order15Slice50
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order15Slice60
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order15Slice70
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order15Slice80
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order15Slice90
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order15Slice100
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order15Slice110
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order15Slice120

namespace Jones.FourteenCrossing.SevenFrontier.Order15

open AdjacentProjection ThirteenCrossing

private def sizes : List Nat := [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 1]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem reduces {w : BraidWord 6}
    (eligible : w ∈ signedPackedCandidates 6 order (loweringHints (decodeIndices 6 order)))
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    IsUnknot ⟨6,w⟩ ∨ w ∈ pending := by
  apply reduces_of_sevenPackedSlices (sizes := sizes) checkedReplays declared_eq _ _ eligible knot unit
  · decide +kernel
  · simp only [sizes, consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨slice0, slice10, slice20, slice30, slice40, slice50, slice60, slice70, slice80, slice90, slice100, slice110, slice120, True.intro⟩

end Jones.FourteenCrossing.SevenFrontier.Order15
