import Proofs.ThirteenCrossingHintedProfiles.Profile33223Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Batch11

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders33223.all fun r => (signedPackedCandidates6WithSlots r (hints33223 r)).all
      finish33223) = true := by
  simp only [orders33223, rows33223, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows33223_0_covered, rows33223_1_covered, rows33223_2_covered, rows33223_3_covered,
    rows33223_4_covered, rows33223_5_covered, rows33223_6_covered, rows33223_7_covered,
    rows33223_8_covered, rows33223_9_covered, rows33223_10_covered, rows33223_11_covered, Bool.and_self]

theorem cover33223 : OrdersCoveredWithHints 5 (ordersFor 5 [3, 3, 2, 2, 3]) hints33223 := by
  rw [orders33223_exact]
  exact ordersCovered_of_sixStrandSlotCheck _ _ _ candidates_checked finish33223_sound

end Jones.ThirteenCrossing.HintedProfiles
