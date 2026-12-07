import Proofs.SymmetricCyclicProjectionReplay

namespace Jones.FourteenCrossing.FiveFrontier3452

open AdjacentProjection

def routes12 : List SymmetricCyclicRoute := [
  ⟨[0, 0, 1, 3, 2, 1, 1, 0, 1, 2, 3, 2, 2, 2], [], [(3, true)]⟩,
  ⟨[0, 0, 1, 2, 1, 1, 0, 1, 3, 2, 3, 2, 2, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (8, false), (8, false)]⟩,
  ⟨[0, 0, 1, 2, 1, 1, 0, 1, 2, 3, 2, 3, 2, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (0, true), (7, false), (7, false)]⟩,
  ⟨[0, 0, 1, 3, 2, 1, 1, 0, 1, 2, 2, 2, 3, 2], [], [(3, true)]⟩,
  ⟨[0, 0, 1, 2, 1, 1, 0, 1, 3, 2, 2, 2, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (8, false), (8, false)]⟩,
  ⟨[0, 0, 1, 2, 1, 1, 0, 1, 2, 2, 3, 2, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (0, true), (7, false), (7, false)]⟩,
  ⟨[0, 0, 1, 2, 1, 1, 0, 1, 2, 3, 2, 2, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (0, true), (7, false), (7, false)]⟩,
  ⟨[0, 0, 1, 2, 1, 1, 0, 1, 2, 2, 2, 3, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (0, true), (7, false), (7, false)]⟩,
  ⟨[0, 0, 1, 1, 1, 0, 3, 2, 1, 2, 3, 2, 2, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 1, 1, 0, 2, 1, 3, 2, 3, 2, 2, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (8, false), (8, false)]⟩,
  ⟨[0, 0, 1, 1, 1, 0, 2, 1, 2, 3, 2, 3, 2, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (0, true), (7, false), (7, false)]⟩,
  ⟨[0, 0, 1, 1, 1, 0, 3, 2, 1, 2, 2, 2, 3, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 1, 1, 0, 2, 1, 3, 2, 2, 2, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (8, false), (8, false)]⟩,
  ⟨[0, 0, 1, 1, 1, 0, 2, 1, 2, 2, 3, 2, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (0, true), (7, false), (7, false)]⟩,
  ⟨[0, 0, 1, 1, 1, 0, 2, 1, 2, 3, 2, 2, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (0, true), (7, false), (7, false)]⟩,
  ⟨[0, 0, 1, 1, 1, 0, 2, 1, 2, 2, 2, 3, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (0, true), (7, false), (7, false)]⟩,
  ⟨[0, 1, 0, 2, 2, 2, 3, 2, 1, 0, 1, 1, 2, 3], [], [(0, true), (0, true), (1, true), (1, true), (1, true), (1,
    true), (1, true)]⟩,
  ⟨[0, 1, 0, 2, 3, 2, 1, 0, 2, 2, 1, 1, 2, 3], [], [(0, true), (0, true), (1, true), (1, true), (1, true)]⟩,
  ⟨[0, 1, 0, 2, 3, 2, 1, 0, 1, 2, 2, 1, 2, 3], [], [(0, true), (0, true), (1, true), (1, true), (1, true)]⟩,
  ⟨[0, 1, 0, 2, 1, 0, 1, 3, 2, 2, 2, 1, 3, 2], [], [(0, true), (0, true), (1, true)]⟩,
  ⟨[0, 1, 0, 2, 1, 0, 1, 2, 2, 3, 2, 1, 3, 2], [], [(0, true), (0, true), (1, true)]⟩,
  ⟨[0, 1, 0, 2, 1, 0, 1, 2, 3, 2, 2, 1, 2, 3], [], [(0, true), (0, true), (1, true)]⟩,
  ⟨[0, 1, 0, 2, 1, 0, 1, 2, 2, 2, 1, 3, 2, 3], [], [(0, true), (0, true), (1, true)]⟩,
  ⟨[0, 1, 0, 2, 2, 3, 2, 1, 0, 1, 1, 2, 3, 2], [], [(0, true), (0, true), (1, true), (1, true), (1, true), (1,
    true)]⟩,
  ⟨[0, 1, 0, 2, 3, 2, 1, 0, 2, 1, 1, 2, 3, 2], [], [(0, true), (0, true), (1, true), (1, true), (1, true)]⟩,
  ⟨[0, 1, 0, 2, 3, 2, 1, 0, 2, 1, 1, 2, 2, 3], [], [(0, true), (0, true), (1, true), (1, true), (1, true)]⟩,
  ⟨[0, 1, 0, 2, 3, 2, 1, 0, 1, 2, 1, 2, 3, 2], [], [(0, true), (0, true), (1, true), (1, true), (1, true)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem routes12_checked : routes12.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel


end Jones.FourteenCrossing.FiveFrontier3452
