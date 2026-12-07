import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Signings290Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Signings290Slice1
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Signings290Slice2
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Signings290Slice3
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Signings290Slice4
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Signings290Slice5
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Signings290Slice6
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Signings290Slice7

namespace Jones.FourteenCrossing.FiveFrontier3452

open Signings290Inputs

private theorem order290_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_input_slices (sizes := [256, 256, 256, 256, 256, 256, 256, 256])
  · rw [hints_checked]
    exact words_bounded
  · rw [hints_checked]
    simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
      slice0_checked, slice1_checked, slice2_checked, slice3_checked, slice4_checked, slice5_checked, slice6_checked, slice7_checked] <;> rfl

theorem signings290_checked :
    ((kept.drop 290).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes kept[290]! && true) = true
  rw [order_eq]
  simp [order290_checked]

end Jones.FourteenCrossing.FiveFrontier3452
