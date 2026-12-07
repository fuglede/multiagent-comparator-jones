import Proofs.ThirteenCrossingHintedProfiles.Table

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem orders_exact : ordersFor 3 [5, 2, 6] = orders526 := by
  rw [ordersFor_eq_maximalRunSeeds 3 2 _ (by decide) (by decide)]
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem candidates_empty :
    (orders526.all fun r => (signedCandidatesWithSlots 3 r (profileLoweringHints 3 r)).isEmpty) = true := by
  decide +kernel

theorem cover526 : OrdersCoveredWithHints 3 (ordersFor 3 [5, 2, 6]) (profileLoweringHints 3) := by
  rw [orders_exact]
  exact ordersCovered_of_emptyCandidates _ candidates_empty

end Jones.ThirteenCrossing.HintedProfiles
