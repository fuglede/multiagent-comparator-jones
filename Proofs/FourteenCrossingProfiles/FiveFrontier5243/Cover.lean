import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Stems0
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Stems6
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Stems12
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Signings0
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Signings2
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Signings4
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Signings6
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Signings8
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Signings10
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Signings12
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Signings14
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Signings16
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Signings18
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Signings20
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Signings22
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Signings24
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Signings26
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Signings28

namespace Jones.FourteenCrossing.FiveFrontier5243

open AdjacentProjection ThirteenCrossing

private def stemSizes : List Nat := [6, 6, 6]

private theorem all_stems_checked :
    (consecutiveSlices 0 stemSizes).all (checkFiveStemOrders profile (exclusions ++ kept)) = true := by
  simp only [stemSizes, consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    stems0_checked,
    stems6_checked,
    stems12_checked]
  rfl

private def signingSizes : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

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
    signings26_checked,
    signings28_checked]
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

end Jones.FourteenCrossing.FiveFrontier5243
