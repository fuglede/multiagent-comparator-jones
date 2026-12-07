import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Signings90Slice0
import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Signings90Slice1
import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Signings90Slice2
import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Signings90Slice3
import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Signings90Slice4
import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Signings90Slice5
import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Signings90Slice6
import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Signings90Slice7

namespace Jones.FourteenCrossing.FiveFrontier4442

open Signings90Inputs

private theorem order90_checked : FiveBandCases.checkOrder hints replayCodes order = true := by
  rw [FiveBandCases.checkOrder, codes_checked]
  change checkFivePackedOrderWith hints listed order = true
  apply checkFivePackedOrderWith_of_signing_input_slices (sizes := [256, 256, 256, 256, 256, 256, 256, 256])
  · rw [hints_checked]
    exact words_bounded
  · rw [hints_checked]
    simp only [consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
      slice0_checked, slice1_checked, slice2_checked, slice3_checked, slice4_checked, slice5_checked, slice6_checked, slice7_checked] <;> rfl

theorem signings90_checked :
    ((kept.drop 90).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  change (FiveBandCases.checkOrder hints replayCodes kept[90]! && true) = true
  rw [order_eq]
  simp [order90_checked]

end Jones.FourteenCrossing.FiveFrontier4442
