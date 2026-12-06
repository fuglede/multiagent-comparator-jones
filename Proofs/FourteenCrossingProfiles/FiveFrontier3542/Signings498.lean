import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Signings498Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Signings498Slice1

namespace Jones.FourteenCrossing.FiveFrontier3542

open Signings498Inputs

private theorem order498_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_input_slices (sizes := [512, 512])
  · rw [hints_checked]
    exact words_bounded
  · rw [hints_checked]
    simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
      slice0_checked, slice1_checked] <;> rfl

set_option maxRecDepth 8192 in
theorem signings498_checked :
    ((kept.drop 498).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes kept[498]! && true) = true
  rw [order_eq]
  simp [order498_checked]

end Jones.FourteenCrossing.FiveFrontier3542
