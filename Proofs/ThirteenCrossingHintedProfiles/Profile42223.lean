import Proofs.ThirteenCrossingHintedProfiles.Profile42223Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Batch4

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders42223.all fun r => (signedPackedCandidates6WithSlots r (hints42223 r)).all
      finish42223) = true := by
  simp only [orders42223, rows42223, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows42223_0_covered, rows42223_1_covered, rows42223_2_covered, rows42223_3_covered,
    rows42223_4_covered, Bool.and_self]

theorem cover42223 : OrdersCoveredWithHints 5 (ordersFor 5 [4, 2, 2, 2, 3]) hints42223 := by
  rw [orders42223_exact]
  exact ordersCovered_of_sixStrandSlotCheck _ _ _ candidates_checked finish42223_sound

end Jones.ThirteenCrossing.HintedProfiles
