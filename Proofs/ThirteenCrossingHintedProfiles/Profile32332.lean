import Proofs.ThirteenCrossingHintedProfiles.Profile32332Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch18
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch19
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch20
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch21
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch22
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch23
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch24
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch25
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch26
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch27
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch28
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch29
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch30
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch31
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch32
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch33
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Batch34

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders32332.all fun r => (signedPackedCandidates6WithSlots r (hints32332 r)).all
      finish32332) = true := by
  simp only [orders32332, rows32332, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows32332_0_covered, rows32332_1_covered, rows32332_2_covered, rows32332_3_covered,
    rows32332_4_covered, rows32332_5_covered, rows32332_6_covered, rows32332_7_covered,
    rows32332_8_covered, rows32332_9_covered, rows32332_10_covered, rows32332_11_covered,
    rows32332_12_covered, rows32332_13_covered, rows32332_14_covered, rows32332_15_covered,
    rows32332_16_covered, rows32332_17_covered, rows32332_18_covered, rows32332_19_covered,
    rows32332_20_covered, rows32332_21_covered, rows32332_22_covered, rows32332_23_covered,
    rows32332_24_covered, rows32332_25_covered, rows32332_26_covered, rows32332_27_covered,
    rows32332_28_covered, rows32332_29_covered, rows32332_30_covered, rows32332_31_covered,
    rows32332_32_covered, rows32332_33_covered, rows32332_34_covered, Bool.and_self]

theorem cover32332 : OrdersCoveredWithHints 5 (ordersFor 5 [3, 2, 3, 3, 2]) hints32332 := by
  rw [orders32332_exact]
  exact ordersCovered_of_sixStrandSlotCheck _ _ _ candidates_checked finish32332_sound

end Jones.ThirteenCrossing.HintedProfiles
