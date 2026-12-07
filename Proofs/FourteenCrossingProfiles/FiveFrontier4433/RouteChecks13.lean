import Proofs.SymmetricCyclicProjectionReplay

namespace Jones.FourteenCrossing.FiveFrontier4433

open AdjacentProjection

def routes13 : List SymmetricCyclicRoute := [
  ⟨[0, 0, 0, 1, 0, 3, 3, 2, 1, 1, 1, 3, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 2, 1, 1, 1, 3, 3, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 3, 2, 1, 1, 1, 2, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 2, 1, 1, 1, 2, 3, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 2, 1, 1, 1, 3, 2, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 2, 1, 1, 1, 2, 3, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 1, 3, 3, 2, 1, 1, 3, 2, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 1, 3, 2, 1, 1, 3, 3, 2, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 1, 3, 3, 2, 1, 1, 2, 3, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 1, 3, 2, 1, 1, 2, 3, 3, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 1, 3, 2, 1, 1, 3, 2, 2, 3], [], [(6, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 1, 3, 2, 1, 1, 2, 3, 2, 3], [], [(6, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 1, 1, 3, 3, 2, 1, 3, 2, 2], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 1, 1, 3, 2, 1, 3, 3, 2, 2], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 1, 1, 3, 3, 2, 1, 2, 3, 2], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 1, 1, 3, 2, 1, 2, 3, 3, 2], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 1, 1, 3, 2, 1, 3, 2, 2, 3], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 1, 1, 3, 2, 1, 2, 3, 2, 3], [], [(7, true)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem routes13_checked : routes13.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel


end Jones.FourteenCrossing.FiveFrontier4433
