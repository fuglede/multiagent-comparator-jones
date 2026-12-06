import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order12InputCheck
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order12Slice0
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order12Slice10
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order12Slice20
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order12Slice30
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order12Slice40
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order12Slice50
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order12Slice60

namespace Jones.FourteenCrossing.SevenFrontier.Order12

open AdjacentProjection ThirteenCrossing

private def sizes : List Nat := [10, 10, 10, 10, 10, 10, 1]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem reduces {w : BraidWord 6}
    (eligible : w ∈ signedPackedCandidates 6 order (loweringHints (decodeIndices 6 order)))
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    IsUnknot ⟨6,w⟩ ∨ w ∈ pending := by
  apply reduces_of_sevenPackedSlices (sizes := sizes) checkedReplays declared_eq _ _ eligible knot unit
  · decide +kernel
  · simp only [sizes, consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨slice0, slice10, slice20, slice30, slice40, slice50, slice60, True.intro⟩

end Jones.FourteenCrossing.SevenFrontier.Order12
