import Proofs.ThirteenCrossingHintedProfiles.Profile24232Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Batch18

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders24232.all fun r => (signedPackedCandidates6WithSlots r (hints24232 r)).all
      finish24232) = true := by
  simp only [orders24232, rows24232, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows24232_0_covered, rows24232_1_covered, rows24232_2_covered, rows24232_3_covered,
    rows24232_4_covered, rows24232_5_covered, rows24232_6_covered, rows24232_7_covered,
    rows24232_8_covered, rows24232_9_covered, rows24232_10_covered, rows24232_11_covered,
    rows24232_12_covered, rows24232_13_covered, rows24232_14_covered, rows24232_15_covered,
    rows24232_16_covered, rows24232_17_covered, rows24232_18_covered, Bool.and_self]

theorem cover24232 : OrdersCoveredWithHints 5 (ordersFor 5 [2, 4, 2, 3, 2]) hints24232 := by
  rw [orders24232_exact]
  exact ordersCovered_of_sixStrandSlotCheck _ _ _ candidates_checked finish24232_sound

end Jones.ThirteenCrossing.HintedProfiles
