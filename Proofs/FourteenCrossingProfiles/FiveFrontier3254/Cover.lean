import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Stems0
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Stems4
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Stems8
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Stems12
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Signings0
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Signings1
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Signings2
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Signings3
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Signings4
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Signings5
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Signings6
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Signings7
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Signings8
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Signings9
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Signings10
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Signings11
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Signings12

namespace Jones.FourteenCrossing.FiveFrontier3254

open AdjacentProjection ThirteenCrossing

private def stemSizes : List Nat := [4, 4, 4, 2]

private theorem all_stems_checked :
    (consecutiveSlices 0 stemSizes).all (checkFiveStemOrders profile (exclusions ++ kept)) = true := by
  simp only [stemSizes, consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    stems0_checked,
    stems4_checked,
    stems8_checked,
    stems12_checked]
  rfl

private def signingSizes : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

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
    signings12_checked]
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

end Jones.FourteenCrossing.FiveFrontier3254
