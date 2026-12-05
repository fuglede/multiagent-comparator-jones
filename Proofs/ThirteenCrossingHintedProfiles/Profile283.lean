import Proofs.ThirteenCrossingHintedProfiles.Profile283Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile283Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile283Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile283Batch2

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders283.all fun r => (signedCandidatesWithSlots 3 r (profileLoweringHints 3 r)).all
      (listedShortening shortenings283)) = true := by
  simp only [orders283, List.all_append, batch283_0_checked, batch283_1_checked, batch283_2_checked, Bool.and_self]

theorem cover283 : OrdersCoveredWithHints 3 (ordersFor 3 [2, 8, 3]) (profileLoweringHints 3) := by
  rw [orders283_exact]
  exact ordersCovered_of_slotCheck 3 _ _ _ candidates_checked
    (listedShortening_sound shortenings283 shortenings283_checked)

end Jones.ThirteenCrossing.HintedProfiles
