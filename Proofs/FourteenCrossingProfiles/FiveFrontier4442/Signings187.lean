import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Signings187Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Signings187Slice1
import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Signings187Slice2

namespace Jones.FourteenCrossing.FiveFrontier4442

open AdjacentProjection BoundaryMatchingTransfer Signings187Inputs

private theorem order187_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_slices (sizes := [170, 170, 149]) words_bounded
  change (consecutiveSlices 0 [170, 170, 149]).all (fun slice =>
    packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 order)
      ((words.drop slice.1).take slice.2)) = true
  simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    slice0_checked, slice1_checked, slice2_checked] <;> rfl

theorem signings187_checked :
    ((kept.drop 187).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes kept[187]! && true) = true
  rw [order_eq]
  simp [order187_checked]

end Jones.FourteenCrossing.FiveFrontier4442
