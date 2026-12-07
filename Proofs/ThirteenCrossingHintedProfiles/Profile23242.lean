import Proofs.ThirteenCrossingHintedProfiles.Profile23242Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile23242Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile23242Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile23242Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile23242Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile23242Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile23242Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile23242Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile23242Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile23242Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile23242Batch9

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders23242.all fun r => (signedPackedCandidates6WithSlots r (profileLoweringHints 5 r)).all
      finish23242) = true := by
  simp only [orders23242, rows23242, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows23242_0_covered, rows23242_1_covered, rows23242_2_covered, rows23242_3_covered,
    rows23242_4_covered, rows23242_5_covered, rows23242_6_covered, rows23242_7_covered,
    rows23242_8_covered, rows23242_9_covered, Bool.and_self]

theorem cover23242 : OrdersCoveredWithHints 5 (ordersFor 5 [2, 3, 2, 4, 2]) (profileLoweringHints 5) := by
  rw [orders23242_exact]
  exact ordersCovered_of_sixStrandSlotCheck _ _ _ candidates_checked finish23242_sound

end Jones.ThirteenCrossing.HintedProfiles
