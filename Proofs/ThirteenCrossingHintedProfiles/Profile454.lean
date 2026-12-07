import Proofs.ThirteenCrossingHintedProfiles.Profile454Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch18
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch19
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch20
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch21
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch22
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch23
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch24
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch25
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch26
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch27
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch28
import Proofs.ThirteenCrossingHintedProfiles.Profile454Batch29

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders454.all fun r => (signedPackedCandidates4WithSlots r (hints454 r)).all
      finish454) = true := by
  simp only [orders454, rows454, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows454_0_covered, rows454_1_covered, rows454_2_covered, rows454_3_covered,
    rows454_4_covered, rows454_5_covered, rows454_6_covered, rows454_7_covered,
    rows454_8_covered, rows454_9_covered, rows454_10_covered, rows454_11_covered,
    rows454_12_covered, rows454_13_covered, rows454_14_covered, rows454_15_covered,
    rows454_16_covered, rows454_17_covered, rows454_18_covered, rows454_19_covered,
    rows454_20_covered, rows454_21_covered, rows454_22_covered, rows454_23_covered,
    rows454_24_covered, rows454_25_covered, rows454_26_covered, rows454_27_covered,
    rows454_28_covered, rows454_29_covered, Bool.and_self]

theorem cover454 : OrdersCoveredWithHints 3 (ordersFor 3 [4, 5, 4]) hints454 := by
  rw [orders454_exact]
  exact ordersCovered_of_fourStrandSlotCheck _ _ _ candidates_checked finish454_sound

end Jones.ThirteenCrossing.HintedProfiles
