import Proofs.ThirteenCrossingHintedProfiles.Profile472Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch18
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch19
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch20
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch21
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch22
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch23
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch24
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch25
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch26
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch27
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch28
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch29
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch30
import Proofs.ThirteenCrossingHintedProfiles.Profile472Batch31

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders472.all fun r => (signedPackedCandidates4WithSlots r (hints472 r)).all
      finish472) = true := by
  simp only [orders472, rows472, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows472_0_covered, rows472_1_covered, rows472_2_covered, rows472_3_covered,
    rows472_4_covered, rows472_5_covered, rows472_6_covered, rows472_7_covered,
    rows472_8_covered, rows472_9_covered, rows472_10_covered, rows472_11_covered,
    rows472_12_covered, rows472_13_covered, rows472_14_covered, rows472_15_covered,
    rows472_16_covered, rows472_17_covered, rows472_18_covered, rows472_19_covered,
    rows472_20_covered, rows472_21_covered, rows472_22_covered, rows472_23_covered,
    rows472_24_covered, rows472_25_covered, rows472_26_covered, rows472_27_covered,
    rows472_28_covered, rows472_29_covered, rows472_30_covered, rows472_31_covered, Bool.and_self]

theorem cover472 : OrdersCoveredWithHints 3 (ordersFor 3 [4, 7, 2]) hints472 := by
  rw [orders472_exact]
  exact ordersCovered_of_fourStrandSlotCheck _ _ _ candidates_checked finish472_sound

end Jones.ThirteenCrossing.HintedProfiles
