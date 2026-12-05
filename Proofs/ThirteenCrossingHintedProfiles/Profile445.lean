import Proofs.ThirteenCrossingHintedProfiles.Profile445Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile445Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile445Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile445Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile445Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile445Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile445Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile445Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile445Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile445Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile445Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile445Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile445Batch11

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders445.all fun r => (signedCandidatesWithSlots 3 r (profileLoweringHints 3 r)).all
      finish445) = true := by
  simp only [orders445, rows445, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows445_0_covered, rows445_1_covered, rows445_2_covered, rows445_3_covered,
    rows445_4_covered, rows445_5_covered, rows445_6_covered, rows445_7_covered,
    rows445_8_covered, rows445_9_covered, rows445_10_covered, rows445_11_covered, Bool.and_self]

theorem cover445 : OrdersCoveredWithHints 3 (ordersFor 3 [4, 4, 5]) (profileLoweringHints 3) := by
  rw [orders445_exact]
  exact ordersCovered_of_slotCheck 3 _ _ _ candidates_checked finish445_sound

end Jones.ThirteenCrossing.HintedProfiles
