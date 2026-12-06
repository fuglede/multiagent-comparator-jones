import Proofs.FourteenCrossingProfiles.FiveFrontier4343.Signings3Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier4343.Signings3Slice1
import Proofs.FourteenCrossingProfiles.FiveFrontier4343.Signings3Slice2
import Proofs.FourteenCrossingProfiles.FiveFrontier4343.Signings3Slice3

namespace Jones.FourteenCrossing.FiveFrontier4343

open AdjacentProjection BoundaryMatchingTransfer Signings3Inputs

private theorem order3_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_slices (sizes := [243,243,243,243]) words_bounded
  change (consecutiveSlices 0 [243,243,243,243]).all (fun slice =>
    packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 order)
      ((words.drop slice.1).take slice.2)) = true
  simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    slice0_checked, slice1_checked, slice2_checked, slice3_checked] <;> rfl

theorem signings3_checked :
    ((kept.drop 3).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes order && true) = true
  simp [order3_checked]

end Jones.FourteenCrossing.FiveFrontier4343
