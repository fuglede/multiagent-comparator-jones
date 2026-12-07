import Proofs.ThirteenCrossingHintedProfiles.Profile634Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile634Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile634Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile634Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile634Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile634Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile634Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile634Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile634Batch7

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders634.all fun r => (signedPackedCandidates4WithSlots r (profileLoweringHints 3 r)).all
      finish634) = true := by
  simp only [orders634, rows634, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows634_0_covered, rows634_1_covered, rows634_2_covered, rows634_3_covered,
    rows634_4_covered, rows634_5_covered, rows634_6_covered, rows634_7_covered, Bool.and_self]

theorem cover634 : OrdersCoveredWithHints 3 (ordersFor 3 [6, 3, 4]) (profileLoweringHints 3) := by
  rw [orders634_exact]
  exact ordersCovered_of_fourStrandSlotCheck _ _ _ candidates_checked finish634_sound

end Jones.ThirteenCrossing.HintedProfiles
