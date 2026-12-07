import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Signings527Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Signings527Slice1

namespace Jones.FourteenCrossing.FiveFrontier3542

open Signings527Inputs

private theorem order527_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_input_slices (sizes := [512, 512])
  · rw [hints_checked]
    exact words_bounded
  · rw [hints_checked]
    simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
      slice0_checked, slice1_checked] <;> rfl

set_option maxRecDepth 8192 in
theorem signings527_checked :
    ((kept.drop 527).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes kept[527]! && true) = true
  rw [order_eq]
  simp [order527_checked]

end Jones.FourteenCrossing.FiveFrontier3542
