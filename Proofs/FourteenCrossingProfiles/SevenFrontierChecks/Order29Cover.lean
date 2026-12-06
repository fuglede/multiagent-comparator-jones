import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order29InputCheck
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order29Slice0
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order29Slice7
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order29Slice21
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order29Slice14

namespace Jones.FourteenCrossing.SevenFrontier.Order29

open AdjacentProjection ThirteenCrossing

private def sizes : List Nat := [7, 7, 7, 8]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem reduces {w : BraidWord 6}
    (eligible : w ∈ signedPackedCandidates 6 order (loweringHints (decodeIndices 6 order)))
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    IsUnknot ⟨6,w⟩ ∨ w ∈ pending := by
  apply reduces_of_sevenPackedSlices (sizes := sizes) checkedReplays declared_eq _ _ eligible knot unit
  · decide +kernel
  · simp only [sizes, consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨slice0, slice7, slice14, slice21, True.intro⟩

end Jones.FourteenCrossing.SevenFrontier.Order29
