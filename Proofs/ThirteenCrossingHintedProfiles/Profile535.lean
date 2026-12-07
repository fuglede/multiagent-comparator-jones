import Proofs.ThirteenCrossingHintedProfiles.Profile535Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile535Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile535Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile535Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile535Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile535Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile535Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile535Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile535Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile535Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile535Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile535Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile535Batch11

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders535.all fun r => (signedCandidatesWithSlots 3 r (profileLoweringHints 3 r)).all
      finish535) = true := by
  simp only [orders535, rows535, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows535_0_covered, rows535_1_covered, rows535_2_covered, rows535_3_covered,
    rows535_4_covered, rows535_5_covered, rows535_6_covered, rows535_7_covered,
    rows535_8_covered, rows535_9_covered, rows535_10_covered, rows535_11_covered, Bool.and_self]

theorem cover535 : OrdersCoveredWithHints 3 (ordersFor 3 [5, 3, 5]) (profileLoweringHints 3) := by
  rw [orders535_exact]
  exact ordersCovered_of_slotCheck 3 _ _ _ candidates_checked finish535_sound

end Jones.ThirteenCrossing.HintedProfiles
