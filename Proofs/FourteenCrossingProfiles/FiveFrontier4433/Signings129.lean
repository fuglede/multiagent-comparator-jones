import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings129Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings129Slice1
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings129Slice2
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings129Slice3

namespace Jones.FourteenCrossing.FiveFrontier4433

open AdjacentProjection BoundaryMatchingTransfer Signings129Inputs

private theorem order129_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_slices (sizes := [145, 145, 145, 63]) words_bounded
  change (consecutiveSlices 0 [145, 145, 145, 63]).all (fun slice =>
    packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 order)
      ((words.drop slice.1).take slice.2)) = true
  simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    slice0_checked, slice1_checked, slice2_checked, slice3_checked] <;> rfl

theorem signings129_checked :
    ((kept.drop 129).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes order && true) = true
  simp [order129_checked]

end Jones.FourteenCrossing.FiveFrontier4433
