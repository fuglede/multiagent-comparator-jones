import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem orders_exact : ordersFor 3 [6, 2, 5] = orders625 := by
  rw [ordersFor_eq_reflectedLastSeeds 3 (by decide) _]
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem candidates_checked :
    (orders625.all fun r => (signedCandidatesWithSlots 3 r (profileLoweringHints 3 r)).all
      (listedShortening shortenings625)) = true := by
  decide +kernel

theorem cover625 : OrdersCoveredWithHints 3 (ordersFor 3 [6, 2, 5]) (profileLoweringHints 3) := by
  rw [orders_exact]
  exact ordersCovered_of_slotCheck 3 _ _ _ candidates_checked
    (listedShortening_sound shortenings625 shortenings625_checked)

end Jones.ThirteenCrossing.HintedProfiles
