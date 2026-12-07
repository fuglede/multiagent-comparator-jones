import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings13Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings13Slice1
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings13Slice2

namespace Jones.FourteenCrossing.FiveFrontier4433

open AdjacentProjection BoundaryMatchingTransfer Signings13Inputs

private theorem order13_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_slices (sizes := [170, 170, 158]) words_bounded
  change (consecutiveSlices 0 [170, 170, 158]).all (fun slice =>
    packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 order)
      ((words.drop slice.1).take slice.2)) = true
  simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    slice0_checked, slice1_checked, slice2_checked] <;> rfl

theorem signings13_checked :
    ((kept.drop 13).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes order && true) = true
  simp [order13_checked]

end Jones.FourteenCrossing.FiveFrontier4433
