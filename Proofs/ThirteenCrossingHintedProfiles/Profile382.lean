import Proofs.ThirteenCrossingHintedProfiles.Profile382Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch15
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch16
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch17
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch18
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch19
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch20
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch21
import Proofs.ThirteenCrossingHintedProfiles.Profile382Batch22

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders382.all fun r => (signedPackedCandidates4WithSlots r (hints382 r)).all
      finish382) = true := by
  simp only [orders382, rows382, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows382_0_covered, rows382_1_covered, rows382_2_covered, rows382_3_covered,
    rows382_4_covered, rows382_5_covered, rows382_6_covered, rows382_7_covered,
    rows382_8_covered, rows382_9_covered, rows382_10_covered, rows382_11_covered,
    rows382_12_covered, rows382_13_covered, rows382_14_covered, rows382_15_covered,
    rows382_16_covered, rows382_17_covered, rows382_18_covered, rows382_19_covered,
    rows382_20_covered, rows382_21_covered, rows382_22_covered, Bool.and_self]

theorem cover382 : OrdersCoveredWithHints 3 (ordersFor 3 [3, 8, 2]) hints382 := by
  rw [orders382_exact]
  exact ordersCovered_of_fourStrandSlotCheck _ _ _ candidates_checked finish382_sound

end Jones.ThirteenCrossing.HintedProfiles
