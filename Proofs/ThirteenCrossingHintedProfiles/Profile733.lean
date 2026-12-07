import Proofs.ThirteenCrossingHintedProfiles.Profile733Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile733Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile733Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile733Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile733Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile733Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile733Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile733Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile733Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile733Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile733Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile733Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile733Batch11

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders733.all fun r => (signedCandidatesWithSlots 3 r (profileLoweringHints 3 r)).all
      finish733) = true := by
  simp only [orders733, rows733, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows733_0_covered, rows733_1_covered, rows733_2_covered, rows733_3_covered,
    rows733_4_covered, rows733_5_covered, rows733_6_covered, rows733_7_covered,
    rows733_8_covered, rows733_9_covered, rows733_10_covered, rows733_11_covered, Bool.and_self]

theorem cover733 : OrdersCoveredWithHints 3 (ordersFor 3 [7, 3, 3]) (profileLoweringHints 3) := by
  rw [orders733_exact]
  exact ordersCovered_of_slotCheck 3 _ _ _ candidates_checked finish733_sound

end Jones.ThirteenCrossing.HintedProfiles
