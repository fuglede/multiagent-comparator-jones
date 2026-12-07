import Proofs.ThirteenCrossingHintedProfiles.Table

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem orders_exact : ordersFor 3 [7, 2, 4] = orders724 := by
  rw [ordersFor_eq_maximalRunSeeds 3 2 _ (by decide) (by decide)]
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem candidates_empty :
    (orders724.all fun r => (signedCandidatesWithSlots 3 r (profileLoweringHints 3 r)).isEmpty) = true := by
  decide +kernel

theorem cover724 : OrdersCoveredWithHints 3 (ordersFor 3 [7, 2, 4]) (profileLoweringHints 3) := by
  rw [orders_exact]
  exact ordersCovered_of_emptyCandidates _ candidates_empty

end Jones.ThirteenCrossing.HintedProfiles
