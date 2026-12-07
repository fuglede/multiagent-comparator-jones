import Proofs.ThirteenCrossingProfileBatches

/-! The six-strand profile `[3,2,2,2,4]` has no surviving unsigned orders. -/

namespace Jones.ThirteenCrossing

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem orders32224_empty : ordersFor 5 [3,2,2,2,4] = [] := by
  rw [ordersFor_eq_maximalRunSeeds 5 2 _ (by decide) (by decide)]
  decide +kernel

theorem cover32224 : OrdersCovered 5 (ordersFor 5 [3,2,2,2,4]) := by
  rw [orders32224_empty]
  intro r listed
  exact (List.not_mem_nil listed).elim

end Jones.ThirteenCrossing
