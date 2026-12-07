import Proofs.SymmetricCyclicProjectionReplay

namespace Jones.FourteenCrossing.FiveFrontier3533

open AdjacentProjection

def routes15 : List SymmetricCyclicRoute := [
  ⟨[0, 0, 1, 0, 1, 1, 1, 3, 2, 1, 2, 3, 2, 3], [], [(7, true)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem routes15_checked : routes15.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel


end Jones.FourteenCrossing.FiveFrontier3533
