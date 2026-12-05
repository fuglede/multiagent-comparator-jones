import Proofs.ThirteenCrossingHintedProfiles.Table

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem orders_exact : ordersFor 3 [4, 3, 6] = orders436 := by
  rw [ordersFor_eq_maximalRunSeeds 3 2 _ (by decide) (by decide)]
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem candidates_empty :
    (orders436.all fun r => (signedCandidatesWithSlots 3 r (profileLoweringHints 3 r)).isEmpty) = true := by
  decide +kernel

theorem cover436 : OrdersCoveredWithHints 3 (ordersFor 3 [4, 3, 6]) (profileLoweringHints 3) := by
  rw [orders_exact]
  exact ordersCovered_of_emptyCandidates _ candidates_empty

end Jones.ThirteenCrossing.HintedProfiles
