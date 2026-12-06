import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order9InputCheck
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order9Slice0
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order9Slice15
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order9Slice30
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order9Slice45
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order9Slice52
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order9Slice60

namespace Jones.FourteenCrossing.SevenFrontier.Order9

open AdjacentProjection ThirteenCrossing

private def sizes : List Nat := [15, 15, 15, 7, 8, 2]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem reduces {w : BraidWord 6}
    (eligible : w ∈ signedPackedCandidates 6 order (loweringHints (decodeIndices 6 order)))
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    IsUnknot ⟨6,w⟩ ∨ w ∈ pending := by
  apply reduces_of_sevenPackedSlices (sizes := sizes) checkedReplays declared_eq _ _ eligible knot unit
  · decide +kernel
  · simp only [sizes, consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨slice0, slice15, slice30, slice45, slice52, slice60, True.intro⟩

end Jones.FourteenCrossing.SevenFrontier.Order9
