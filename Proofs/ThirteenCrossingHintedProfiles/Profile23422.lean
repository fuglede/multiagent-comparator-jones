import Proofs.ThirteenCrossingHintedProfiles.Profile23422Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch18
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch19
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch20
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch21
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch22
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch23
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Batch24

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders23422.all fun r => (signedPackedCandidates6WithSlots r (hints23422 r)).all
      finish23422) = true := by
  simp only [orders23422, rows23422, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows23422_0_covered, rows23422_1_covered, rows23422_2_covered, rows23422_3_covered,
    rows23422_4_covered, rows23422_5_covered, rows23422_6_covered, rows23422_7_covered,
    rows23422_8_covered, rows23422_9_covered, rows23422_10_covered, rows23422_11_covered,
    rows23422_12_covered, rows23422_13_covered, rows23422_14_covered, rows23422_15_covered,
    rows23422_16_covered, rows23422_17_covered, rows23422_18_covered, rows23422_19_covered,
    rows23422_20_covered, rows23422_21_covered, rows23422_22_covered, rows23422_23_covered,
    rows23422_24_covered, Bool.and_self]

theorem cover23422 : OrdersCoveredWithHints 5 (ordersFor 5 [2, 3, 4, 2, 2]) hints23422 := by
  rw [orders23422_exact]
  exact ordersCovered_of_sixStrandSlotCheck _ _ _ candidates_checked finish23422_sound

end Jones.ThirteenCrossing.HintedProfiles
