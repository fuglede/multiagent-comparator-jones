import Proofs.ThirteenCrossingHintedProfiles.Profile42322Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile42322Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile42322Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile42322Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile42322Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile42322Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile42322Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile42322Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile42322Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile42322Batch8

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders42322.all fun r => (signedPackedCandidates6WithSlots r (hints42322 r)).all
      finish42322) = true := by
  simp only [orders42322, rows42322, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows42322_0_covered, rows42322_1_covered, rows42322_2_covered, rows42322_3_covered,
    rows42322_4_covered, rows42322_5_covered, rows42322_6_covered, rows42322_7_covered,
    rows42322_8_covered, Bool.and_self]

theorem cover42322 : OrdersCoveredWithHints 5 (ordersFor 5 [4, 2, 3, 2, 2]) hints42322 := by
  rw [orders42322_exact]
  exact ordersCovered_of_sixStrandSlotCheck _ _ _ candidates_checked finish42322_sound

end Jones.ThirteenCrossing.HintedProfiles
