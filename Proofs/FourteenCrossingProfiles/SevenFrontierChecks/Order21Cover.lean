import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order21InputCheck
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order21Slice0
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order21Slice12
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order21Slice24
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order21Slice36
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order21Slice48
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order21Slice60

namespace Jones.FourteenCrossing.SevenFrontier.Order21

open AdjacentProjection ThirteenCrossing

private def sizes : List Nat := [12, 12, 12, 12, 12, 3]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem reduces {w : BraidWord 6}
    (eligible : w ∈ signedPackedCandidates 6 order (loweringHints (decodeIndices 6 order)))
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    IsUnknot ⟨6,w⟩ ∨ w ∈ pending := by
  apply reduces_of_sevenPackedSlices (sizes := sizes) checkedReplays declared_eq _ _ eligible knot unit
  · decide +kernel
  · simp only [sizes, consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨slice0, slice12, slice24, slice36, slice48, slice60, True.intro⟩

end Jones.FourteenCrossing.SevenFrontier.Order21
