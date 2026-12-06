import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Signings195Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Signings195Slice1
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Signings195Slice2
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Signings195Slice3
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Signings195Slice4
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Signings195Slice5
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Signings195Slice6
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Signings195Slice7

namespace Jones.FourteenCrossing.FiveFrontier3353

open Signings195Inputs

private theorem order195_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_input_slices (sizes := [256, 256, 256, 256, 256, 256, 256, 256])
  · rw [hints_checked]
    exact words_bounded
  · rw [hints_checked]
    simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
      slice0_checked, slice1_checked, slice2_checked, slice3_checked, slice4_checked, slice5_checked, slice6_checked, slice7_checked] <;> rfl

theorem signings195_checked :
    ((kept.drop 195).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes kept[195]! && true) = true
  rw [order_eq]
  simp [order195_checked]

end Jones.FourteenCrossing.FiveFrontier3353
