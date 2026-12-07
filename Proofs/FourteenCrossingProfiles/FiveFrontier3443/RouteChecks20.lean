import Proofs.SymmetricCyclicProjectionReplay

namespace Jones.FourteenCrossing.FiveFrontier3443

open AdjacentProjection

def routes20 : List SymmetricCyclicRoute := [
  ⟨[0, 0, 1, 0, 3, 3, 2, 1, 1, 1, 2, 2, 3, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 1, 1, 3, 2, 2, 3, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 1, 1, 2, 2, 3, 3, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 1, 1, 3, 2, 2, 2, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 1, 1, 2, 3, 2, 2, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 1, 1, 2, 2, 3, 2, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 1, 3, 3, 2, 1, 3, 2, 2, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 1, 3, 2, 1, 3, 3, 2, 2, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 1, 3, 3, 2, 1, 2, 3, 2, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 1, 3, 2, 1, 3, 2, 3, 2, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 1, 3, 2, 1, 2, 3, 3, 2, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 1, 3, 3, 2, 1, 2, 2, 3, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 1, 3, 2, 1, 3, 2, 2, 3, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 1, 3, 2, 1, 2, 2, 3, 3, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 1, 3, 2, 1, 3, 2, 2, 2, 3], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 1, 3, 2, 1, 2, 3, 2, 2, 3], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 1, 3, 2, 1, 2, 2, 3, 2, 3], [], [(6, true)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem routes20_checked : routes20.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel


end Jones.FourteenCrossing.FiveFrontier3443
