import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Stems0
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Stems4
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Stems8
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Stems12
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Stems16
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Stems20
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Stems21
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Stems22
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Stems23
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Stems24
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Stems25
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Stems26
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Stems27
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings0
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings2
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings4
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings6
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings7
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings8
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings10
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings12
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings14
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings16
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings18
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings20
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings22
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings24
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings26
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings28
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings30
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings32
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings34
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings36
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings38
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings40
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings42
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings44
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings46
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings48
import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Signings50

namespace Jones.FourteenCrossing.FiveFrontier4253

open AdjacentProjection ThirteenCrossing

private def stemSizes : List Nat := [4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem all_stems_checked :
    (consecutiveSlices 0 stemSizes).all (fun slice =>
      checkFiveStemOrderIndices profile (exclusions ++ kept).toArray slice (stemIndices slice)) = true := by
  simp only [stemSizes, consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    stems0_checked,
    stems4_checked,
    stems8_checked,
    stems12_checked,
    stems16_checked,
    stems20_checked, stems21_checked, stems22_checked, stems23_checked,
    stems24_checked, stems25_checked, stems26_checked, stems27_checked]
  rfl

private def signingSizes : List Nat :=
  [2, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem kept_checked : kept.all (FiveBandCases.checkOrder hints replayCodes) = true := by
  apply all_of_checked_five_slices (sizes := signingSizes) (by decide +kernel)
  simp only [signingSizes, consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    signings0_checked,
    signings2_checked,
    signings4_checked,
    signings6_checked, signings7_checked,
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
    signings46_checked,
    signings48_checked,
    signings50_checked]
  rfl

/-- Detect this profile once the orders with checked lowerings are excluded. -/
theorem covered {r : List Nat} (listed : r ∈ ordersFor 4 profile)
    (unlowered : r ∉ exclusions) {w : BraidWord 4}
    (eligible : w ∈ signedPackedCandidates 4 r (hints r))
    (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) : IsUnknot ⟨4,w⟩ := by
  have covers : ordersFor 4 profile ⊆ exclusions ++ kept :=
    orders_subset_of_checked_five_stem_indices (sizes := stemSizes)
      (by rw [cachedStems_eq]; decide +kernel) all_stems_checked
  have retained := (List.mem_append.mp (covers listed)).resolve_left unlowered
  exact FiveBandCases.detects_of_checkOrder paths_checked replayCodes_checked
    (List.all_eq_true.mp kept_checked _ retained) eligible knot unit

end Jones.FourteenCrossing.FiveFrontier4253
