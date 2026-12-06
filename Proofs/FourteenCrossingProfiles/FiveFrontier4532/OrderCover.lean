import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems0
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems14
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems28
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems42
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems56
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems70
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems84
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems98
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems112
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems126
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems140
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems154
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems168
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems182
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems196
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems210
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems224
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems238
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems252
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems266
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems280
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems294
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems308
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems322
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems336
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems350
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems364
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems378
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems392
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems406
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems420
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems434
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems448
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems462
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems476
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems490
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems504
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems518
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems532
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems546
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems560
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems574
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems588
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems602
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems616
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems630
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems644
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems658
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems672
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems686
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems700
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems714
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems728
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems742
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems756
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems770
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems784
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems798
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems812
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems826
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems840
import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Stems854

namespace Jones.FourteenCrossing.FiveFrontier4532

open ThirteenCrossing

private def stemSizes : List Nat := [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 10]

private theorem all_stems_checked :
    (consecutiveSlices 0 stemSizes).all (fun slice =>
      checkFiveStemOrderIndices profile (exclusions ++ kept).toArray slice (stemIndices slice)) = true := by
  simp only [stemSizes, consecutiveSlices, List.all_cons, List.all_nil, Nat.reduceAdd,
    stems0_checked,
    stems14_checked,
    stems28_checked,
    stems42_checked,
    stems56_checked,
    stems70_checked,
    stems84_checked,
    stems98_checked,
    stems112_checked,
    stems126_checked,
    stems140_checked,
    stems154_checked,
    stems168_checked,
    stems182_checked,
    stems196_checked,
    stems210_checked,
    stems224_checked,
    stems238_checked,
    stems252_checked,
    stems266_checked,
    stems280_checked,
    stems294_checked,
    stems308_checked,
    stems322_checked,
    stems336_checked,
    stems350_checked,
    stems364_checked,
    stems378_checked,
    stems392_checked,
    stems406_checked,
    stems420_checked,
    stems434_checked,
    stems448_checked,
    stems462_checked,
    stems476_checked,
    stems490_checked,
    stems504_checked,
    stems518_checked,
    stems532_checked,
    stems546_checked,
    stems560_checked,
    stems574_checked,
    stems588_checked,
    stems602_checked,
    stems616_checked,
    stems630_checked,
    stems644_checked,
    stems658_checked,
    stems672_checked,
    stems686_checked,
    stems700_checked,
    stems714_checked,
    stems728_checked,
    stems742_checked,
    stems756_checked,
    stems770_checked,
    stems784_checked,
    stems798_checked,
    stems812_checked,
    stems826_checked,
    stems840_checked,
    stems854_checked]
  rfl

theorem orders_covered : ordersFor 4 profile ⊆ exclusions ++ kept :=
  orders_subset_of_checked_five_stem_indices (sizes := stemSizes)
    (by rw [cachedStems_eq]; decide +kernel) all_stems_checked

end Jones.FourteenCrossing.FiveFrontier4532
