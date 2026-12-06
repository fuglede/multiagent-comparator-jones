import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Stems0
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Stems9
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Stems18
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Stems27
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Stems36
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Stems45
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Stems54
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Stems63
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Stems72
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Stems81
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Stems90
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Stems99
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Stems108
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Stems117
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Stems126
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Stems135
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings0
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings2
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings4
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings6
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings8
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings10
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings12
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings14
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings16
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings18
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings20
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings22
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings24
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings26
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings28
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings30
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings32
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings34
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings36
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings38
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings40
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings42
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings44
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Signings46

namespace Jones.FourteenCrossing.FiveFrontier5423

open AdjacentProjection ThirteenCrossing

private def stemSizes : List Nat := [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]

private theorem all_stems_checked :
    (consecutiveSlices 0 stemSizes).all (checkFiveStemOrders profile (exclusions ++ kept)) = true := by
  simp only [stemSizes, consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    stems0_checked,
    stems9_checked,
    stems18_checked,
    stems27_checked,
    stems36_checked,
    stems45_checked,
    stems54_checked,
    stems63_checked,
    stems72_checked,
    stems81_checked,
    stems90_checked,
    stems99_checked,
    stems108_checked,
    stems117_checked,
    stems126_checked,
    stems135_checked]
  rfl

private def signingSizes : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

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
    signings28_checked,
    signings30_checked,
    signings32_checked,
    signings34_checked,
    signings36_checked,
    signings38_checked,
    signings40_checked,
    signings42_checked,
    signings44_checked,
    signings46_checked]
  rfl

/-- Detect this profile once the orders with checked lowerings are excluded. -/
theorem covered {r : List Nat} (listed : r ∈ ordersFor 4 profile)
    (unlowered : r ∉ exclusions) {w : BraidWord 4}
    (eligible : w ∈ signedPackedCandidates 4 r (hints r))
    (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) : IsUnknot ⟨4,w⟩ := by
  have covers : ordersFor 4 profile ⊆ exclusions ++ kept :=
    orders_subset_of_checked_five_stems (sizes := stemSizes)
      (by rw [cachedStems_eq]; decide +kernel) all_stems_checked
  have retained := (List.mem_append.mp (covers listed)).resolve_left unlowered
  exact FiveBandCases.detects_of_checkOrder paths_checked replayCodes_checked
    (List.all_eq_true.mp kept_checked _ retained) eligible knot unit

end Jones.FourteenCrossing.FiveFrontier5423
