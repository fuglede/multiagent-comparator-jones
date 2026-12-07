import Proofs.FourteenCrossingProfiles.FiveFrontier2552.Signings22Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier2552.Signings22Slice1
import Proofs.FourteenCrossingProfiles.FiveFrontier2552.Signings22Slice2
import Proofs.FourteenCrossingProfiles.FiveFrontier2552.Signings22Slice3

namespace Jones.FourteenCrossing.FiveFrontier2552

open Signings22Inputs

private theorem order22_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_input_slices (sizes := [256, 256, 256, 256])
  · rw [hints_checked]
    exact words_bounded
  · rw [hints_checked]
    simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
      slice0_checked, slice1_checked, slice2_checked, slice3_checked] <;> rfl

theorem signings22_checked :
    ((kept.drop 22).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes kept[22]! && true) = true
  rw [order_eq]
  simp [order22_checked]

end Jones.FourteenCrossing.FiveFrontier2552
