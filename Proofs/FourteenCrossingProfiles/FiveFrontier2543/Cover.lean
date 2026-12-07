import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems0
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems18
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems36
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems54
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems72
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems90
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems108
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems126
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems144
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems162
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems180
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems198
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems216
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems234
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems252
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems270
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems288
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems306
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems324
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems342
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems360
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems378
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems396
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems414
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems432
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Stems450
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Signings0
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Signings2
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Signings4
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Signings6
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Signings8
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Signings10
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Signings12
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Signings14
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Signings16
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Signings18

namespace Jones.FourteenCrossing.FiveFrontier2543

open AdjacentProjection ThirteenCrossing

private def stemSizes : List Nat := [18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18]

private theorem all_stems_checked :
    (consecutiveSlices 0 stemSizes).all (checkFiveStemOrders profile (exclusions ++ kept)) = true := by
  simp only [stemSizes, consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    stems0_checked,
    stems18_checked,
    stems36_checked,
    stems54_checked,
    stems72_checked,
    stems90_checked,
    stems108_checked,
    stems126_checked,
    stems144_checked,
    stems162_checked,
    stems180_checked,
    stems198_checked,
    stems216_checked,
    stems234_checked,
    stems252_checked,
    stems270_checked,
    stems288_checked,
    stems306_checked,
    stems324_checked,
    stems342_checked,
    stems360_checked,
    stems378_checked,
    stems396_checked,
    stems414_checked,
    stems432_checked,
    stems450_checked]
  rfl

private def signingSizes : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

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
    signings18_checked]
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

end Jones.FourteenCrossing.FiveFrontier2543
