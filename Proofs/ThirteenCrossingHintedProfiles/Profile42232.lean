import Proofs.ThirteenCrossingHintedProfiles.Profile42232Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile42232Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile42232Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile42232Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile42232Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile42232Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile42232Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile42232Batch6

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders42232.all fun r => (signedPackedCandidates6WithSlots r (hints42232 r)).all
      finish42232) = true := by
  simp only [orders42232, rows42232, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows42232_0_covered, rows42232_1_covered, rows42232_2_covered, rows42232_3_covered,
    rows42232_4_covered, rows42232_5_covered, rows42232_6_covered, Bool.and_self]

theorem cover42232 : OrdersCoveredWithHints 5 (ordersFor 5 [4, 2, 2, 3, 2]) hints42232 := by
  rw [orders42232_exact]
  exact ordersCovered_of_sixStrandSlotCheck _ _ _ candidates_checked finish42232_sound

end Jones.ThirteenCrossing.HintedProfiles
