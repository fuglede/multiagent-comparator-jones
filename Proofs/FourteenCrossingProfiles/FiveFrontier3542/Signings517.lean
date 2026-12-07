import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Signings517Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Signings517Slice1
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Signings517Slice2
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Signings517Slice3
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Signings517Slice4
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Signings517Slice5
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Signings517Slice6
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Signings517Slice7

namespace Jones.FourteenCrossing.FiveFrontier3542

open Signings517Inputs

private theorem order517_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_input_slices (sizes := [256, 256, 256, 256, 256, 256, 256, 256])
  · rw [hints_checked]
    exact words_bounded
  · rw [hints_checked]
    simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
      slice0_checked, slice1_checked, slice2_checked, slice3_checked, slice4_checked, slice5_checked, slice6_checked, slice7_checked] <;> rfl

set_option maxRecDepth 8192 in
theorem signings517_checked :
    ((kept.drop 517).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes kept[517]! && true) = true
  rw [order_eq]
  simp [order517_checked]

end Jones.FourteenCrossing.FiveFrontier3542
