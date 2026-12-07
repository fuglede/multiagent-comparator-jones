import Proofs.ThirteenCrossingHintedProfiles.Profile292Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile292Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile292Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile292Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile292Batch3
import Proofs.ThirteenCrossingHintedProfiles.Profile292Batch4
import Proofs.ThirteenCrossingHintedProfiles.Profile292Batch5
import Proofs.ThirteenCrossingHintedProfiles.Profile292Batch6

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders292.all fun r => (signedCandidatesWithSlots 3 r (profileLoweringHints 3 r)).all
      (listedShortening shortenings292)) = true := by
  simp only [orders292, List.all_append, batch292_0_checked, batch292_1_checked, batch292_2_checked, batch292_3_checked, batch292_4_checked, batch292_5_checked, batch292_6_checked, Bool.and_self]

theorem cover292 : OrdersCoveredWithHints 3 (ordersFor 3 [2, 9, 2]) (profileLoweringHints 3) := by
  rw [orders292_exact]
  exact ordersCovered_of_slotCheck 3 _ _ _ candidates_checked
    (listedShortening_sound shortenings292 shortenings292_checked)

end Jones.ThirteenCrossing.HintedProfiles
