import Proofs.FourteenCrossingProfiles.FiveFrontier2552.Signings39Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier2552.Signings39Slice1
import Proofs.FourteenCrossingProfiles.FiveFrontier2552.Signings39Slice2
import Proofs.FourteenCrossingProfiles.FiveFrontier2552.Signings39Slice3

namespace Jones.FourteenCrossing.FiveFrontier2552

open Signings39Inputs

private theorem order39_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_input_slices (sizes := [256, 256, 256, 256])
  · rw [hints_checked]
    exact words_bounded
  · rw [hints_checked]
    simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
      slice0_checked, slice1_checked, slice2_checked, slice3_checked] <;> rfl

theorem signings39_checked :
    ((kept.drop 39).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes kept[39]! && true) = true
  rw [order_eq]
  simp [order39_checked]

end Jones.FourteenCrossing.FiveFrontier2552
