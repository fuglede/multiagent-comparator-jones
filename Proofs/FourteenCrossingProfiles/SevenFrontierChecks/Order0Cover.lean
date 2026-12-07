import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order0InputCheck
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order0Slice0
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order0Slice30
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order0Slice60
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order0Slice120
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order0Slice150
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order0Slice180
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order0Slice240
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order0Slice300
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order0Slice360
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order0Slice420

namespace Jones.FourteenCrossing.SevenFrontier.Order0

open AdjacentProjection ThirteenCrossing

private def sizes : List Nat := [30, 30, 60, 30, 30, 60, 60, 60, 60, 44]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem reduces {w : BraidWord 6}
    (eligible : w ∈ signedPackedCandidates 6 order (loweringHints (decodeIndices 6 order)))
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    IsUnknot ⟨6,w⟩ ∨ w ∈ pending := by
  apply reduces_of_sevenPackedSlices (sizes := sizes) checkedReplays declared_eq _ _ eligible knot unit
  · decide +kernel
  · simp only [sizes, consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨slice0, slice30, slice60, slice120, slice150, slice180, slice240, slice300, slice360, slice420, True.intro⟩

end Jones.FourteenCrossing.SevenFrontier.Order0
