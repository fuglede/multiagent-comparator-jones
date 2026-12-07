import Proofs.ThirteenCrossingHintedProfiles.Profile32242Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch18
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch19
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch20
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch21
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch22
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Batch23

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders32242.all fun r => (remainingSignedPackedCandidates6 r (hints32242 r) (finish32242 r)).isEmpty) = true := by
  simp only [orders32242, rows32242, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows32242_0_covered, rows32242_1_covered, rows32242_2_covered, rows32242_3_covered,
    rows32242_4_covered, rows32242_5_covered, rows32242_6_covered, rows32242_7_covered,
    rows32242_8_covered, rows32242_9_covered, rows32242_10_covered, rows32242_11_covered,
    rows32242_12_covered, rows32242_13_covered, rows32242_14_covered, rows32242_15_covered,
    rows32242_16_covered, rows32242_17_covered, rows32242_18_covered, rows32242_19_covered,
    rows32242_20_covered, rows32242_21_covered, rows32242_22_covered, rows32242_23_covered, Bool.and_self]

theorem cover32242 : OrdersCoveredWithHints 5 (ordersFor 5 [3, 2, 2, 4, 2]) hints32242 := by
  rw [orders32242_exact]
  exact ordersCovered_of_sixStrandReplayCheck _ _ _ candidates_checked finish32242_sound

end Jones.ThirteenCrossing.HintedProfiles
