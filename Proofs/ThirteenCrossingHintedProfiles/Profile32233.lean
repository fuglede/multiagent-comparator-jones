import Proofs.ThirteenCrossingHintedProfiles.Profile32233Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Batch16

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders32233.all fun r => (remainingSignedPackedCandidates6 r (hints32233 r) (finish32233 r)).isEmpty) = true := by
  simp only [orders32233, rows32233, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows32233_0_covered, rows32233_1_covered, rows32233_2_covered, rows32233_3_covered,
    rows32233_4_covered, rows32233_5_covered, rows32233_6_covered, rows32233_7_covered,
    rows32233_8_covered, rows32233_9_covered, rows32233_10_covered, rows32233_11_covered,
    rows32233_12_covered, rows32233_13_covered, rows32233_14_covered, rows32233_15_covered,
    rows32233_16_covered, Bool.and_self]

theorem cover32233 : OrdersCoveredWithHints 5 (ordersFor 5 [3, 2, 2, 3, 3]) hints32233 := by
  rw [orders32233_exact]
  exact ordersCovered_of_sixStrandReplayCheck _ _ _ candidates_checked finish32233_sound

end Jones.ThirteenCrossing.HintedProfiles
