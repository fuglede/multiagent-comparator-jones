import Proofs.ThirteenCrossingHintedProfiles.Profile32323Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile32323Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile32323Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile32323Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile32323Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile32323Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile32323Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile32323Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile32323Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile32323Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile32323Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile32323Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile32323Batch11

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders32323.all fun r => (signedPackedCandidates6WithSlots r (hints32323 r)).all
      finish32323) = true := by
  simp only [orders32323, rows32323, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows32323_0_covered, rows32323_1_covered, rows32323_2_covered, rows32323_3_covered,
    rows32323_4_covered, rows32323_5_covered, rows32323_6_covered, rows32323_7_covered,
    rows32323_8_covered, rows32323_9_covered, rows32323_10_covered, rows32323_11_covered, Bool.and_self]

theorem cover32323 : OrdersCoveredWithHints 5 (ordersFor 5 [3, 2, 3, 2, 3]) hints32323 := by
  rw [orders32323_exact]
  exact ordersCovered_of_sixStrandSlotCheck _ _ _ candidates_checked finish32323_sound

end Jones.ThirteenCrossing.HintedProfiles
