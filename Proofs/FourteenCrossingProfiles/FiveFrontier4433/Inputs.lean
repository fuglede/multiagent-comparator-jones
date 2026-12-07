import Proofs.FourteenCrossingProfiles.FiveFrontier4433.ReplayCodes0
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.ReplayCodes1
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.ReplayCodes2
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.ReplayCodes3
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.ReplayCodes4
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.ReplayCodes5
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.ReplayCodes6

namespace Jones.FourteenCrossing.FiveFrontier4433

private theorem checkCodes_append (left right : List (List Nat × List Nat)) :
    FiveBandCases.checkCodes paths (left ++ right) =
      (FiveBandCases.checkCodes paths left && FiveBandCases.checkCodes paths right) := by
  simp [FiveBandCases.checkCodes]

def replayCodes : List (List Nat × List Nat) :=
  replayCodes0 ++ replayCodes1 ++ replayCodes2 ++ replayCodes3 ++ replayCodes4 ++ replayCodes5 ++ replayCodes6

theorem replayCodes_checked : FiveBandCases.checkCodes paths replayCodes = true := by
  simp only [replayCodes, checkCodes_append, replayCodes0_checked, replayCodes1_checked, replayCodes2_checked, replayCodes3_checked, replayCodes4_checked, replayCodes5_checked, replayCodes6_checked]
  rfl

end Jones.FourteenCrossing.FiveFrontier4433
