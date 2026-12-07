import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings100Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings100Slice1
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings100Slice2
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings100Slice3

namespace Jones.FourteenCrossing.FiveFrontier4433

open AdjacentProjection BoundaryMatchingTransfer Signings100Inputs

private theorem order100_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_slices (sizes := [145, 145, 145, 50]) words_bounded
  change (consecutiveSlices 0 [145, 145, 145, 50]).all (fun slice =>
    packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 order)
      ((words.drop slice.1).take slice.2)) = true
  simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    slice0_checked, slice1_checked, slice2_checked, slice3_checked] <;> rfl

theorem signings100_checked :
    ((kept.drop 100).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes order && true) = true
  simp [order100_checked]

end Jones.FourteenCrossing.FiveFrontier4433
