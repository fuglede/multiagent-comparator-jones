import Proofs.SymmetricCyclicProjectionReplay

namespace Jones.FourteenCrossing.FiveFrontier4532

open AdjacentProjection

def routes11 : List SymmetricCyclicRoute := [
  ⟨[0, 0, 0, 1, 0, 1, 3, 2, 1, 1, 3, 2, 1, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 1, 1, 3, 2, 1, 3, 2, 1, 2], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 1, 1, 3, 2, 1, 2, 1, 3, 2], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 1, 1, 1, 3, 2, 3, 2, 1, 2], [], [(8, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 1, 3, 2, 1, 1, 1, 2, 3, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 1, 1, 1, 3, 2, 1, 2, 3, 2], [], [(8, true)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem routes11_checked : routes11.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel


end Jones.FourteenCrossing.FiveFrontier4532
