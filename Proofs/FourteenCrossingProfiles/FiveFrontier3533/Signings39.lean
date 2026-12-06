import Proofs.FourteenCrossingProfiles.FiveFrontier3533.Signings39Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier3533.Signings39Slice1
import Proofs.FourteenCrossingProfiles.FiveFrontier3533.Signings39Slice2
import Proofs.FourteenCrossingProfiles.FiveFrontier3533.Signings39Slice3

namespace Jones.FourteenCrossing.FiveFrontier3533

open AdjacentProjection BoundaryMatchingTransfer Signings39Inputs

private theorem order39_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_slices (sizes := [241,241,241,241])
    (show words.length ≤ 964 from Nat.le_trans words_bounded (by decide))
  change (consecutiveSlices 0 [241,241,241,241]).all (fun slice =>
    packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 order)
      ((words.drop slice.1).take slice.2)) = true
  simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    slice0_checked, slice1_checked, slice2_checked, slice3_checked] <;> rfl

theorem signings39_checked :
    ((kept.drop 39).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes order && true) = true
  simp [order39_checked]

end Jones.FourteenCrossing.FiveFrontier3533
