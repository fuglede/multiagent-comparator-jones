import Proofs.ThirteenCrossingHintedProfiles.Profile742Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile742Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile742Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile742Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile742Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile742Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile742Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile742Batch6
import Proofs.ThirteenCrossingHintedProfiles.Profile742Batch7
import Proofs.ThirteenCrossingHintedProfiles.Profile742Batch8
import Proofs.ThirteenCrossingHintedProfiles.Profile742Batch9
import Proofs.ThirteenCrossingHintedProfiles.Profile742Batch10
import Proofs.ThirteenCrossingHintedProfiles.Profile742Batch11
import Proofs.ThirteenCrossingHintedProfiles.Profile742Batch12
import Proofs.ThirteenCrossingHintedProfiles.Profile742Batch13
import Proofs.ThirteenCrossingHintedProfiles.Profile742Batch14
import Proofs.ThirteenCrossingHintedProfiles.Profile742Batch15

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders742.all fun r => (signedCandidatesWithSlots 3 r (profileLoweringHints 3 r)).all
      finish742) = true := by
  simp only [orders742, rows742, List.map_flatten, List.all_flatten, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, rows742_0_covered, rows742_1_covered, rows742_2_covered, rows742_3_covered,
    rows742_4_covered, rows742_5_covered, rows742_6_covered, rows742_7_covered,
    rows742_8_covered, rows742_9_covered, rows742_10_covered, rows742_11_covered,
    rows742_12_covered, rows742_13_covered, rows742_14_covered, rows742_15_covered, Bool.and_self]

theorem cover742 : OrdersCoveredWithHints 3 (ordersFor 3 [7, 4, 2]) (profileLoweringHints 3) := by
  rw [orders742_exact]
  exact ordersCovered_of_slotCheck 3 _ _ _ candidates_checked finish742_sound

end Jones.ThirteenCrossing.HintedProfiles
