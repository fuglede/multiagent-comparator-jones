import Proofs.ThirteenCrossingHintedProfiles.Profile544Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch18
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch19
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch20
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch21
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch22
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch23
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch24
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch25
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch26
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch27
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch28
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch29
import Proofs.ThirteenCrossingHintedProfiles.Profile544Batch30

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders544.all fun r => (signedPackedCandidates4WithSlots r (hints544 r)).all
      finish544) = true := by
  simp only [orders544, rows544, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows544_0_covered, rows544_1_covered, rows544_2_covered, rows544_3_covered,
    rows544_4_covered, rows544_5_covered, rows544_6_covered, rows544_7_covered,
    rows544_8_covered, rows544_9_covered, rows544_10_covered, rows544_11_covered,
    rows544_12_covered, rows544_13_covered, rows544_14_covered, rows544_15_covered,
    rows544_16_covered, rows544_17_covered, rows544_18_covered, rows544_19_covered,
    rows544_20_covered, rows544_21_covered, rows544_22_covered, rows544_23_covered,
    rows544_24_covered, rows544_25_covered, rows544_26_covered, rows544_27_covered,
    rows544_28_covered, rows544_29_covered, rows544_30_covered, Bool.and_self]

theorem cover544 : OrdersCoveredWithHints 3 (ordersFor 3 [5, 4, 4]) hints544 := by
  rw [orders544_exact]
  exact ordersCovered_of_fourStrandSlotCheck _ _ _ candidates_checked finish544_sound

end Jones.ThirteenCrossing.HintedProfiles
