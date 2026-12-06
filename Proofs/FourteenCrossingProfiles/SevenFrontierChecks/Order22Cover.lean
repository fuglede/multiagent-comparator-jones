import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order22InputCheck
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order22Slice0
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order22Slice15

namespace Jones.FourteenCrossing.SevenFrontier.Order22

open AdjacentProjection ThirteenCrossing

private def sizes : List Nat := [15, 15]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem reduces {w : BraidWord 6}
    (eligible : w ∈ signedPackedCandidates 6 order (loweringHints (decodeIndices 6 order)))
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    IsUnknot ⟨6,w⟩ ∨ w ∈ pending := by
  apply reduces_of_sevenPackedSlices (sizes := sizes) checkedReplays declared_eq _ _ eligible knot unit
  · decide +kernel
  · simp only [sizes, consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨slice0, slice15, True.intro⟩

/-- The signing cover leaves a single explicit candidate for this order. -/
theorem reduces_to_single_signing {w : BraidWord 6}
    (eligible : w ∈ signedPackedCandidates 6 order (loweringHints (decodeIndices 6 order)))
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    IsUnknot ⟨6,w⟩ ∨ w = pendingSigning := by
  simpa only [pending, List.mem_singleton] using reduces eligible knot unit

end Jones.FourteenCrossing.SevenFrontier.Order22
