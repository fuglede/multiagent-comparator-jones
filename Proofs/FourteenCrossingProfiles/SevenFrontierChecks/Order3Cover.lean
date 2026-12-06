import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order3InputCheck
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order3Slice0
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order3Slice120
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order3Slice240
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order3Slice360

namespace Jones.FourteenCrossing.SevenFrontier.Order3

open AdjacentProjection ThirteenCrossing

private def sizes : List Nat := [120, 120, 120, 104]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem reduces {w : BraidWord 6}
    (eligible : w ∈ signedPackedCandidates 6 order (loweringHints (decodeIndices 6 order)))
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    IsUnknot ⟨6,w⟩ ∨ w ∈ pending := by
  apply reduces_of_sevenPackedSlices (sizes := sizes) checkedReplays declared_eq _ _ eligible knot unit
  · decide +kernel
  · simp only [sizes, consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨slice0, slice120, slice240, slice360, True.intro⟩

end Jones.FourteenCrossing.SevenFrontier.Order3
