import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Stems0
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Stems6
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Stems12
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Stems18
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Stems24
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Stems30
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Stems36
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Stems42
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Stems48
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Stems54
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Stems60
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Stems66
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Stems72
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Stems78
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Signings0
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Signings2
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Signings4
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Signings6
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Signings8
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Signings10
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Signings12
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Signings14
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Signings16
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Signings18
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Signings20
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Signings22
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Signings24
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Signings26

namespace Jones.FourteenCrossing.FiveFrontier3344

open AdjacentProjection ThirteenCrossing

private def stemSizes : List Nat := [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]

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
    stems66_checked,
    stems72_checked,
    stems78_checked]
  rfl

private def signingSizes : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]

private theorem kept_checked : kept.all (FiveBandCases.checkOrder hints replayCodes) = true := by
  apply all_of_checked_five_slices (sizes := signingSizes) (by decide +kernel)
  simp only [signingSizes, consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    signings0_checked,
    signings2_checked,
    signings4_checked,
    signings6_checked,
    signings8_checked,
    signings10_checked,
    signings12_checked,
    signings14_checked,
    signings16_checked,
    signings18_checked,
    signings20_checked,
    signings22_checked,
    signings24_checked,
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

end Jones.FourteenCrossing.FiveFrontier3344
