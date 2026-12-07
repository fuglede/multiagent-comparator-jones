import Proofs.FourteenCrossingCertifiedCases
import Proofs.FourteenCrossingFiveFrontierBatches
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.OrderInputs
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin0
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin1
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin2
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin3
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin4
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin5
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin6
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin7
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin8
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin9
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin10
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin11
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin12
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin13
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin14
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin15
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin16
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin17
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin18
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin19
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin20
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin21
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin22
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin23
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin24
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin25
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin26
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin27
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin28
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin29
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin30
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin31
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin32
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Artin33

namespace Jones.FourteenCrossing.FiveFrontier4433

open AdjacentProjection ThirteenCrossing

def hints (order : List Nat) : List LoweringHint := profileHints 4 profile order

def paths : ShorteningTable 4 := paths0 ++ paths1 ++ paths2 ++ paths3 ++ paths4 ++ paths5 ++ paths6 ++ paths7 ++ paths8 ++ paths9 ++ paths10 ++ paths11 ++ paths12 ++ paths13 ++ paths14 ++ paths15 ++ paths16 ++ paths17 ++ paths18 ++ paths19 ++ paths20 ++ paths21 ++ paths22 ++ paths23 ++ paths24 ++ paths25 ++ paths26 ++ paths27 ++ paths28 ++ paths29 ++ paths30 ++ paths31 ++ paths32 ++ paths33

theorem paths_checked : checkReplayTableFor shorteningTarget paths = true := by
  simp only [paths, checkReplayTableFor_append, paths0_checked, paths1_checked, paths2_checked, paths3_checked, paths4_checked, paths5_checked, paths6_checked, paths7_checked, paths8_checked, paths9_checked, paths10_checked, paths11_checked, paths12_checked, paths13_checked, paths14_checked, paths15_checked, paths16_checked, paths17_checked, paths18_checked, paths19_checked, paths20_checked, paths21_checked, paths22_checked, paths23_checked, paths24_checked, paths25_checked, paths26_checked, paths27_checked, paths28_checked, paths29_checked, paths30_checked, paths31_checked, paths32_checked, paths33_checked]
  rfl

end Jones.FourteenCrossing.FiveFrontier4433
