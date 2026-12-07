import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings131Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings131Slice1
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings131Slice2
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings131Slice3

namespace Jones.FourteenCrossing.FiveFrontier4433

open AdjacentProjection BoundaryMatchingTransfer Signings131Inputs

private theorem order131_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_slices (sizes := [145, 145, 145, 63]) words_bounded
  change (consecutiveSlices 0 [145, 145, 145, 63]).all (fun slice =>
    packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 order)
      ((words.drop slice.1).take slice.2)) = true
  simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    slice0_checked, slice1_checked, slice2_checked, slice3_checked] <;> rfl

theorem signings131_checked :
    ((kept.drop 131).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes order && true) = true
  simp [order131_checked]

end Jones.FourteenCrossing.FiveFrontier4433
