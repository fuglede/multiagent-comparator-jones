import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Signings143Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Signings143Slice1
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Signings143Slice2
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Signings143Slice3
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Signings143Slice4
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Signings143Slice5
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Signings143Slice6
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Signings143Slice7

namespace Jones.FourteenCrossing.FiveFrontier3443

open Signings143Inputs

private theorem order143_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_input_slices (sizes := [256, 256, 256, 256, 256, 256, 256, 256])
  · rw [hints_checked]
    exact words_bounded
  · rw [hints_checked]
    simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
      slice0_checked, slice1_checked, slice2_checked, slice3_checked, slice4_checked, slice5_checked, slice6_checked, slice7_checked] <;> rfl

theorem signings143_checked :
    ((kept.drop 143).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes kept[143]! && true) = true
  rw [order_eq]
  simp [order143_checked]

end Jones.FourteenCrossing.FiveFrontier3443
