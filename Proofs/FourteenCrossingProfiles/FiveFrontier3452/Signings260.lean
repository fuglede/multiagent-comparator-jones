import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Signings260Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Signings260Slice1

namespace Jones.FourteenCrossing.FiveFrontier3452

open Signings260Inputs

private theorem order260_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_input_slices (sizes := [512, 512])
  · rw [hints_checked]
    exact words_bounded
  · rw [hints_checked]
    simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
      slice0_checked, slice1_checked] <;> rfl

theorem signings260_checked :
    ((kept.drop 260).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes kept[260]! && true) = true
  rw [order_eq]
  simp [order260_checked]

end Jones.FourteenCrossing.FiveFrontier3452
