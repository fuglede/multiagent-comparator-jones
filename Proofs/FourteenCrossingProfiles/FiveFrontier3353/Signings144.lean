import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Signings144Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Signings144Slice1

namespace Jones.FourteenCrossing.FiveFrontier3353

open Signings144Inputs

private theorem order144_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_input_slices (sizes := [512, 512])
  · rw [hints_checked]
    exact words_bounded
  · rw [hints_checked]
    simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
      slice0_checked, slice1_checked] <;> rfl

theorem signings144_checked :
    ((kept.drop 144).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes kept[144]! && true) = true
  rw [order_eq]
  simp [order144_checked]

end Jones.FourteenCrossing.FiveFrontier3353
