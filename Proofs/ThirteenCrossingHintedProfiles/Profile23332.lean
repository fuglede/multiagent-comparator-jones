import Proofs.ThirteenCrossingHintedProfiles.Profile23332Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch18
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch19
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch20
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch21
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch22
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch23
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch24
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch25
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch26
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch27
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Batch28

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders23332.all fun r => (signedPackedCandidates6WithSlots r (hints23332 r)).all
      finish23332) = true := by
  simp only [orders23332, rows23332, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows23332_0_covered, rows23332_1_covered, rows23332_2_covered, rows23332_3_covered,
    rows23332_4_covered, rows23332_5_covered, rows23332_6_covered, rows23332_7_covered,
    rows23332_8_covered, rows23332_9_covered, rows23332_10_covered, rows23332_11_covered,
    rows23332_12_covered, rows23332_13_covered, rows23332_14_covered, rows23332_15_covered,
    rows23332_16_covered, rows23332_17_covered, rows23332_18_covered, rows23332_19_covered,
    rows23332_20_covered, rows23332_21_covered, rows23332_22_covered, rows23332_23_covered,
    rows23332_24_covered, rows23332_25_covered, rows23332_26_covered, rows23332_27_covered,
    rows23332_28_covered, Bool.and_self]

theorem cover23332 : OrdersCoveredWithHints 5 (ordersFor 5 [2, 3, 3, 3, 2]) hints23332 := by
  rw [orders23332_exact]
  exact ordersCovered_of_sixStrandSlotCheck _ _ _ candidates_checked finish23332_sound

end Jones.ThirteenCrossing.HintedProfiles
