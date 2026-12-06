import Proofs.FourteenCrossingProfiles.FiveFrontier3443.ReplayCodes0
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.ReplayCodes1
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.ReplayCodes2
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.ReplayCodes3
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.ReplayCodes4
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.ReplayCodes5
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.ReplayCodes6
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.ReplayCodes7
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.ReplayCodes8
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.ReplayCodes9
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.ReplayCodes10
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.ReplayCodes11
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.ReplayCodes12
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.ReplayCodes13
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.ReplayCodes14
import Proofs.FourteenCrossingProfiles.FiveFrontier3443.ReplayCodes15

namespace Jones.FourteenCrossing.FiveFrontier3443

private theorem checkCodes_append (left right : List (List Nat × List Nat)) :
    FiveBandCases.checkCodes paths (left ++ right) =
      (FiveBandCases.checkCodes paths left && FiveBandCases.checkCodes paths right) := by
  simp [FiveBandCases.checkCodes]

def replayCodes : List (List Nat × List Nat) :=
  replayCodes0 ++ replayCodes1 ++ replayCodes2 ++ replayCodes3 ++ replayCodes4 ++ replayCodes5 ++ replayCodes6 ++ replayCodes7 ++ replayCodes8 ++ replayCodes9 ++ replayCodes10 ++ replayCodes11 ++ replayCodes12 ++ replayCodes13 ++ replayCodes14 ++ replayCodes15

theorem replayCodes_checked : FiveBandCases.checkCodes paths replayCodes = true := by
  simp only [replayCodes, checkCodes_append, replayCodes0_checked, replayCodes1_checked, replayCodes2_checked, replayCodes3_checked, replayCodes4_checked, replayCodes5_checked, replayCodes6_checked, replayCodes7_checked, replayCodes8_checked, replayCodes9_checked, replayCodes10_checked, replayCodes11_checked, replayCodes12_checked, replayCodes13_checked, replayCodes14_checked, replayCodes15_checked]
  rfl

end Jones.FourteenCrossing.FiveFrontier3443
