import Proofs.FourteenCrossingFiveFrontierBatches
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems0
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems7
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems14
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems21
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems28
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems35
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems42
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems49
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems56
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems63
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems70
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems77
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems84
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems91
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems98
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems105
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems112
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems119
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems126
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems133
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems140
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems147
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems154
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems161
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems168
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems175
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems182
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems189
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems196
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems203
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems210
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems217
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems224
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems231
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems238
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems245
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems252
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems259
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems266
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems269
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems273
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Stems276

namespace Jones.FourteenCrossing.FiveFrontier4433

open AdjacentProjection ThirteenCrossing

private def stemSizes : List Nat := [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 4, 3, 4]

private theorem all_stems_checked :
    (consecutiveSlices 0 stemSizes).all (checkFiveStemOrders profile (exclusions ++ kept)) = true := by
  simp only [stemSizes, consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    stems0_checked,
    stems7_checked,
    stems14_checked,
    stems21_checked,
    stems28_checked,
    stems35_checked,
    stems42_checked,
    stems49_checked,
    stems56_checked,
    stems63_checked,
    stems70_checked,
    stems77_checked,
    stems84_checked,
    stems91_checked,
    stems98_checked,
    stems105_checked,
    stems112_checked,
    stems119_checked,
    stems126_checked,
    stems133_checked,
    stems140_checked,
    stems147_checked,
    stems154_checked,
    stems161_checked,
    stems168_checked,
    stems175_checked,
    stems182_checked,
    stems189_checked,
    stems196_checked,
    stems203_checked,
    stems210_checked,
    stems217_checked,
    stems224_checked,
    stems231_checked,
    stems238_checked,
    stems245_checked,
    stems252_checked,
    stems259_checked,
    stems266_checked, stems269_checked,
    stems273_checked, stems276_checked]
  rfl

theorem orders_covered : ordersFor 4 profile ⊆ exclusions ++ kept :=
  orders_subset_of_checked_five_stems (sizes := stemSizes)
    (by rw [cachedStems_eq]; decide +kernel) all_stems_checked

end Jones.FourteenCrossing.FiveFrontier4433
