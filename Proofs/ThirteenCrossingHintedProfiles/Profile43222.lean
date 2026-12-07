import Proofs.ThirteenCrossingHintedProfiles.Profile43222Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile43222Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile43222Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile43222Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile43222Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile43222Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile43222Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile43222Batch6

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders43222.all fun r => (signedPackedCandidates6WithSlots r (hints43222 r)).all
      finish43222) = true := by
  simp only [orders43222, rows43222, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows43222_0_covered, rows43222_1_covered, rows43222_2_covered, rows43222_3_covered,
    rows43222_4_covered, rows43222_5_covered, rows43222_6_covered, Bool.and_self]

theorem cover43222 : OrdersCoveredWithHints 5 (ordersFor 5 [4, 3, 2, 2, 2]) hints43222 := by
  rw [orders43222_exact]
  exact ordersCovered_of_sixStrandSlotCheck _ _ _ candidates_checked finish43222_sound

end Jones.ThirteenCrossing.HintedProfiles
