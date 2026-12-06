import Proofs.ThirteenCrossingHintedProfiles.Profile32422Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch18
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch19
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch20
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch21
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch22
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch23
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch24
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch25
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Batch26

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders32422.all fun r => (remainingSignedPackedCandidates6 r (hints32422 r) (finish32422 r)).isEmpty) = true := by
  simp only [orders32422, rows32422, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows32422_0_covered, rows32422_1_covered, rows32422_2_covered, rows32422_3_covered,
    rows32422_4_covered, rows32422_5_covered, rows32422_6_covered, rows32422_7_covered,
    rows32422_8_covered, rows32422_9_covered, rows32422_10_covered, rows32422_11_covered,
    rows32422_12_covered, rows32422_13_covered, rows32422_14_covered, rows32422_15_covered,
    rows32422_16_covered, rows32422_17_covered, rows32422_18_covered, rows32422_19_covered,
    rows32422_20_covered, rows32422_21_covered, rows32422_22_covered, rows32422_23_covered,
    rows32422_24_covered, rows32422_25_covered, rows32422_26_covered, Bool.and_self]

theorem cover32422 : OrdersCoveredWithHints 5 (ordersFor 5 [3, 2, 4, 2, 2]) hints32422 := by
  rw [orders32422_exact]
  exact ordersCovered_of_sixStrandReplayCheck _ _ _ candidates_checked finish32422_sound

end Jones.ThirteenCrossing.HintedProfiles
