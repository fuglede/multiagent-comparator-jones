import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems0
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems12
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems24
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems36
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems48
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems60
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems72
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems84
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems96
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems108
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems120
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems132
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems144
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems156
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems168
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems180
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems192
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems204
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems216
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems228
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems240
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems252
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems264
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems276
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems288
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems300
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems312
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems324
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems336
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Stems348
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings0
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings1
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings2
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings3
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings4
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings5
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings6
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings7
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings8
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings9
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings10
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings11
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings12
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings13
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings14
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings15
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings16
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings17
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings18
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Signings19

namespace Jones.FourteenCrossing.FiveFrontier2453

open AdjacentProjection ThirteenCrossing

private def stemSizes : List Nat := [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 3]

private theorem all_stems_checked :
    (consecutiveSlices 0 stemSizes).all (checkFiveStemOrders profile (exclusions ++ kept)) = true := by
  simp only [stemSizes, consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    stems0_checked,
    stems12_checked,
    stems24_checked,
    stems36_checked,
    stems48_checked,
    stems60_checked,
    stems72_checked,
    stems84_checked,
    stems96_checked,
    stems108_checked,
    stems120_checked,
    stems132_checked,
    stems144_checked,
    stems156_checked,
    stems168_checked,
    stems180_checked,
    stems192_checked,
    stems204_checked,
    stems216_checked,
    stems228_checked,
    stems240_checked,
    stems252_checked,
    stems264_checked,
    stems276_checked,
    stems288_checked,
    stems300_checked,
    stems312_checked,
    stems324_checked,
    stems336_checked,
    stems348_checked]
  rfl

private def signingSizes : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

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
    signings19_checked]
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

end Jones.FourteenCrossing.FiveFrontier2453
