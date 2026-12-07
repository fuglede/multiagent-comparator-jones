import Proofs.ThirteenCrossingHintedProfiles.Profile22432Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch18
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch19
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch20
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch21
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch22
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch23
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Batch24

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders22432.all fun r => (signedPackedCandidates6WithSlots r (hints22432 r)).all
      finish22432) = true := by
  simp only [orders22432, rows22432, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows22432_0_covered, rows22432_1_covered, rows22432_2_covered, rows22432_3_covered,
    rows22432_4_covered, rows22432_5_covered, rows22432_6_covered, rows22432_7_covered,
    rows22432_8_covered, rows22432_9_covered, rows22432_10_covered, rows22432_11_covered,
    rows22432_12_covered, rows22432_13_covered, rows22432_14_covered, rows22432_15_covered,
    rows22432_16_covered, rows22432_17_covered, rows22432_18_covered, rows22432_19_covered,
    rows22432_20_covered, rows22432_21_covered, rows22432_22_covered, rows22432_23_covered,
    rows22432_24_covered, Bool.and_self]

theorem cover22432 : OrdersCoveredWithHints 5 (ordersFor 5 [2, 2, 4, 3, 2]) hints22432 := by
  rw [orders22432_exact]
  exact ordersCovered_of_sixStrandSlotCheck _ _ _ candidates_checked finish22432_sound

end Jones.ThirteenCrossing.HintedProfiles
