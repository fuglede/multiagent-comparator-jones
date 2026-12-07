import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order4InputCheck
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order4Slice0
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order4Slice60
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order4Slice120
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order4Slice180
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order4Slice240

namespace Jones.FourteenCrossing.SevenFrontier.Order4

open AdjacentProjection ThirteenCrossing

private def sizes : List Nat := [60, 60, 60, 60, 2]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem reduces {w : BraidWord 6}
    (eligible : w ∈ signedPackedCandidates 6 order (loweringHints (decodeIndices 6 order)))
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    IsUnknot ⟨6,w⟩ ∨ w ∈ pending := by
  apply reduces_of_sevenPackedSlices (sizes := sizes) checkedReplays declared_eq _ _ eligible knot unit
  · decide +kernel
  · simp only [sizes, consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨slice0, slice60, slice120, slice180, slice240, True.intro⟩

end Jones.FourteenCrossing.SevenFrontier.Order4
