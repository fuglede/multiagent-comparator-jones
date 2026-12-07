import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Stems0
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Stems9
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Stems18
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Stems27
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Stems36
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Stems45
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Stems54
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Stems63
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Stems72
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Stems81
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Stems90
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings0
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings2
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings4
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings6
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings8
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings10
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings12
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings14
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings16
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings18
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings20
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings22
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings24
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings26
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings28
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings30
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings32
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings34
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings36
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings38
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings40
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings42
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings44
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings46
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings48
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings50
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings52
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings54
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings56
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings58
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings60
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings62
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings64
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings66
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings68
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings70
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings72
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings74
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings76
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings78
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings80
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings82
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings84
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings86
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings88
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings90
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings92
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings94
import Proofs.FourteenCrossingProfiles.FiveFrontier5333.Signings96

namespace Jones.FourteenCrossing.FiveFrontier5333

open AdjacentProjection ThirteenCrossing

private def stemSizes : List Nat := [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8]

private theorem all_stems_checked :
    (consecutiveSlices 0 stemSizes).all (fun slice =>
      checkFiveStemOrderIndices profile (exclusions ++ kept).toArray slice (stemIndices slice)) = true := by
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
    stems90_checked]
  rfl

private def signingSizes : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]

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
    signings46_checked,
    signings48_checked,
    signings50_checked,
    signings52_checked,
    signings54_checked,
    signings56_checked,
    signings58_checked,
    signings60_checked,
    signings62_checked,
    signings64_checked,
    signings66_checked,
    signings68_checked,
    signings70_checked,
    signings72_checked,
    signings74_checked,
    signings76_checked,
    signings78_checked,
    signings80_checked,
    signings82_checked,
    signings84_checked,
    signings86_checked,
    signings88_checked,
    signings90_checked,
    signings92_checked,
    signings94_checked,
    signings96_checked]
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

end Jones.FourteenCrossing.FiveFrontier5333
