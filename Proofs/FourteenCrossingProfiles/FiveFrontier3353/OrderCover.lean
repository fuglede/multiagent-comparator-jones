import Proofs.FourteenCrossingFiveFrontierBatches
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems0
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems4
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems8
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems12
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems16
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems20
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems24
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems28
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems32
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems36
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems40
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems44
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems48
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems52
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems56
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems60
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems64
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems68
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems72
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems76
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems80
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems84
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems88
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems92
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems96
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems100
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems104
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems108
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems112
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems116
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems120
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems124
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems126
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems128
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems132
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems134
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems136
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems138
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems140
import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Stems142

namespace Jones.FourteenCrossing.FiveFrontier3353

open AdjacentProjection ThirteenCrossing

private def stemSizes : List Nat := [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 4, 2, 2, 2, 2, 2, 2]

private theorem all_stems_checked :
    (consecutiveSlices 0 stemSizes).all (fun slice =>
      checkFiveStemOrderIndices profile (exclusions ++ kept).toArray slice (stemIndices slice)) = true := by
  simp only [stemSizes, consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    stems0_checked,
    stems4_checked,
    stems8_checked,
    stems12_checked,
    stems16_checked,
    stems20_checked,
    stems24_checked,
    stems28_checked,
    stems32_checked,
    stems36_checked,
    stems40_checked,
    stems44_checked,
    stems48_checked,
    stems52_checked,
    stems56_checked,
    stems60_checked,
    stems64_checked,
    stems68_checked,
    stems72_checked,
    stems76_checked,
    stems80_checked,
    stems84_checked,
    stems88_checked,
    stems92_checked,
    stems96_checked,
    stems100_checked,
    stems104_checked,
    stems108_checked,
    stems112_checked,
    stems116_checked,
    stems120_checked,
    stems124_checked,
    stems126_checked,
    stems128_checked,
    stems132_checked,
    stems134_checked,
    stems136_checked,
    stems138_checked,
    stems140_checked,
    stems142_checked]
  rfl

theorem orders_covered : ordersFor 4 profile ⊆ exclusions ++ kept :=
  orders_subset_of_checked_five_stem_indices (sizes := stemSizes)
    (by rw [cachedStems_eq]; decide +kernel) all_stems_checked

end Jones.FourteenCrossing.FiveFrontier3353
