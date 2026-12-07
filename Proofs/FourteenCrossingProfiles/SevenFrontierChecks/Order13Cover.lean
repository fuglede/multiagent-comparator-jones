import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13InputCheck
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13Slice0
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13Slice10
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13Slice20
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13Slice30
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13Slice40
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13Slice50
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13Slice60
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13Slice65
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13Slice70
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13Slice80
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13Slice90
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13Slice100
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13Slice110
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13Slice120

namespace Jones.FourteenCrossing.SevenFrontier.Order13

open AdjacentProjection ThirteenCrossing

private def sizes : List Nat := [10, 10, 10, 10, 10, 10, 5, 5, 10, 10, 10, 10, 10, 1]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem reduces {w : BraidWord 6}
    (eligible : w ∈ signedPackedCandidates 6 order (loweringHints (decodeIndices 6 order)))
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    IsUnknot ⟨6,w⟩ ∨ w ∈ pending := by
  apply reduces_of_sevenPackedSlices (sizes := sizes) checkedReplays declared_eq _ _ eligible knot unit
  · decide +kernel
  · simp only [sizes, consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨slice0, slice10, slice20, slice30, slice40, slice50, slice60, slice65, slice70, slice80, slice90, slice100, slice110, slice120, True.intro⟩

end Jones.FourteenCrossing.SevenFrontier.Order13
