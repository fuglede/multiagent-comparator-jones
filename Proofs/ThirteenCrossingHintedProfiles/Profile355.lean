import Proofs.ThirteenCrossingHintedProfiles.Profile355Orders
import Proofs.ThirteenCrossingHintedProfiles.Profile355Batch0
import Proofs.ThirteenCrossingHintedProfiles.Profile355Batch1
import Proofs.ThirteenCrossingHintedProfiles.Profile355Batch2
import Proofs.ThirteenCrossingHintedProfiles.Profile355Batch3

namespace Jones.ThirteenCrossing.HintedProfiles

private theorem candidates_checked :
    (orders355.all fun r => (signedCandidatesWithSlots 3 r (profileLoweringHints 3 r)).all
      finish355) = true := by
  simp only [orders355, List.all_append, batch355_0_checked, batch355_1_checked, batch355_2_checked, batch355_3_checked, Bool.and_self]

theorem cover355 : OrdersCoveredWithHints 3 (ordersFor 3 [3, 5, 5]) (profileLoweringHints 3) := by
  rw [orders355_exact]
  exact ordersCovered_of_slotCheck 3 _ _ _ candidates_checked
    finish355_sound

end Jones.ThirteenCrossing.HintedProfiles
