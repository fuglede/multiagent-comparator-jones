import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings42Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings42Slice1
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings42Slice2
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings42Slice3
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings42Slice4
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings42Slice5
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Signings42Slice6

namespace Jones.FourteenCrossing.FiveFrontier4433

open AdjacentProjection BoundaryMatchingTransfer Signings42Inputs

private theorem order42_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_slices (sizes := [145, 145, 145, 145, 145, 145, 99]) words_bounded
  change (consecutiveSlices 0 [145, 145, 145, 145, 145, 145, 99]).all (fun slice =>
    packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 order)
      ((words.drop slice.1).take slice.2)) = true
  simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    slice0_checked, slice1_checked, slice2_checked, slice3_checked, slice4_checked, slice5_checked, slice6_checked] <;> rfl

theorem signings42_checked :
    ((kept.drop 42).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes kept[42]! && true) = true
  rw [order_eq]
  simp [order42_checked]

end Jones.FourteenCrossing.FiveFrontier4433
