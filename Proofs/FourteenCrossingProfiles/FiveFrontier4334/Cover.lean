import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Stems0
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Stems6
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Stems12
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Stems18
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Stems24
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Stems30
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Stems36
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Stems42
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Stems48
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Stems54
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Stems60
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Stems66
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings0
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings1
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings2
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings3
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings4
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings5
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings6
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings7
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings8
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings9
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings10
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings11
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings12
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings13
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings14
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings15
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings16
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings17
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings18
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings19
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings20
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings21
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings22
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings23
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings24
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings25
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Signings26

namespace Jones.FourteenCrossing.FiveFrontier4334

open AdjacentProjection ThirteenCrossing

private def stemSizes : List Nat := [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4]

private theorem all_stems_checked :
    (consecutiveSlices 0 stemSizes).all (checkFiveStemOrders profile (exclusions ++ kept)) = true := by
  simp only [stemSizes, consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    stems0_checked,
    stems6_checked,
    stems12_checked,
    stems18_checked,
    stems24_checked,
    stems30_checked,
    stems36_checked,
    stems42_checked,
    stems48_checked,
    stems54_checked,
    stems60_checked,
    stems66_checked]
  rfl

private def signingSizes : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem kept_checked : kept.all (FiveBandCases.checkOrder hints replayCodes) = true := by
  apply all_of_checked_five_slices (sizes := signingSizes) (by decide +kernel)
  simp only [signingSizes, consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    signings0_checked,
    signings1_checked,
    signings2_checked,
    signings3_checked,
    signings4_checked,
    signings5_checked,
    signings6_checked,
    signings7_checked,
    signings8_checked,
    signings9_checked,
    signings10_checked,
    signings11_checked,
    signings12_checked,
    signings13_checked,
    signings14_checked,
    signings15_checked,
    signings16_checked,
    signings17_checked,
    signings18_checked,
    signings19_checked,
    signings20_checked,
    signings21_checked,
    signings22_checked,
    signings23_checked,
    signings24_checked,
    signings25_checked,
    signings26_checked]
  rfl

/-- Detect this profile once the orders with checked lowerings are excluded. -/
theorem covered {r : List Nat} (listed : r ∈ ordersFor 4 profile)
    (unlowered : r ∉ exclusions) {w : BraidWord 4}
    (eligible : w ∈ signedPackedCandidates 4 r (hints r))
    (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) : IsUnknot ⟨4,w⟩ := by
  have covers : ordersFor 4 profile ⊆ exclusions ++ kept :=
    orders_subset_of_checked_five_stems (sizes := stemSizes) (by decide +kernel) all_stems_checked
  have retained := (List.mem_append.mp (covers listed)).resolve_left unlowered
  exact FiveBandCases.detects_of_checkOrder paths_checked replayCodes_checked
    (List.all_eq_true.mp kept_checked _ retained) eligible knot unit

end Jones.FourteenCrossing.FiveFrontier4334
