import Proofs.ThirteenCrossingHintedProfiles.Profile652Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch18
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch19
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch20
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch21
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch22
import Proofs.ThirteenCrossingHintedProfiles.Profile652Batch23

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders652.all fun r => (signedPackedCandidates4WithSlots r (profileLoweringHints 3 r)).all
      finish652) = true := by
  simp only [orders652, rows652, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows652_0_covered, rows652_1_covered, rows652_2_covered, rows652_3_covered,
    rows652_4_covered, rows652_5_covered, rows652_6_covered, rows652_7_covered,
    rows652_8_covered, rows652_9_covered, rows652_10_covered, rows652_11_covered,
    rows652_12_covered, rows652_13_covered, rows652_14_covered, rows652_15_covered,
    rows652_16_covered, rows652_17_covered, rows652_18_covered, rows652_19_covered,
    rows652_20_covered, rows652_21_covered, rows652_22_covered, rows652_23_covered, Bool.and_self]

theorem cover652 : OrdersCoveredWithHints 3 (ordersFor 3 [6, 5, 2]) (profileLoweringHints 3) := by
  rw [orders652_exact]
  exact ordersCovered_of_fourStrandSlotCheck _ _ _ candidates_checked finish652_sound

end Jones.ThirteenCrossing.HintedProfiles
