import Proofs.SymmetricCyclicProjectionReplay

namespace Jones.FourteenCrossing.FiveFrontier2552

open AdjacentProjection

def routes0 : List SymmetricCyclicRoute := [
  ⟨[0, 1, 2, 1, 2, 1, 3, 2, 1, 0, 2, 1, 2, 3], [], [(13, false), (13, false), (13, false), (12, false)]⟩,
  ⟨[0, 1, 1, 2, 3, 2, 1, 2, 1, 0, 3, 2, 1, 2], [], [(13, false), (13, false), (11, false)]⟩,
  ⟨[0, 1, 1, 2, 2, 1, 3, 2, 1, 0, 2, 1, 3, 2], [], [(13, false), (12, false), (11, false)]⟩,
  ⟨[0, 1, 1, 3, 2, 1, 2, 3, 2, 1, 0, 2, 1, 2], [], [(3, true)]⟩,
  ⟨[0, 1, 1, 2, 1, 2, 3, 2, 1, 0, 2, 1, 3, 2], [], [(13, false), (12, false), (11, false)]⟩,
  ⟨[0, 1, 1, 2, 1, 2, 3, 2, 1, 0, 2, 1, 2, 3], [], [(13, false), (13, false), (13, false), (12, false)]⟩,
  ⟨[0, 1, 1, 1, 2, 3, 2, 2, 1, 0, 2, 1, 3, 2], [], [(13, false), (12, false), (11, false)]⟩,
  ⟨[0, 1, 1, 1, 2, 2, 3, 2, 1, 0, 2, 1, 3, 2], [], [(13, false), (12, false), (11, false)]⟩,
  ⟨[0, 1, 2, 1, 1, 3, 2, 1, 0, 2, 2, 1, 2, 3], [], [(13, false), (13, false), (13, false), (11, false)]⟩,
  ⟨[0, 1, 1, 2, 1, 3, 2, 1, 0, 2, 3, 2, 1, 2], [], [(13, false), (13, false), (10, false)]⟩,
  ⟨[0, 1, 1, 2, 1, 3, 2, 1, 0, 2, 2, 1, 2, 3], [], [(13, false), (13, false), (13, false), (11, false)]⟩,
  ⟨[0, 1, 1, 1, 2, 3, 2, 1, 0, 2, 3, 2, 1, 2], [], [(13, false), (13, false), (10, false)]⟩,
  ⟨[0, 1, 1, 1, 2, 3, 2, 1, 0, 2, 2, 1, 3, 2], [], [(13, false), (12, false), (10, false)]⟩,
  ⟨[0, 1, 1, 1, 3, 2, 1, 0, 2, 3, 2, 2, 1, 2], [], [(4, true)]⟩,
  ⟨[0, 1, 1, 1, 2, 1, 0, 2, 3, 2, 2, 1, 2, 3], [], [(13, false), (13, false), (13, false), (9, false)]⟩,
  ⟨[0, 1, 2, 1, 1, 3, 2, 1, 0, 2, 1, 2, 3, 2], [], [(13, false), (13, false), (13, false), (13, false), (12,
    false)]⟩,
  ⟨[0, 1, 1, 3, 2, 1, 2, 1, 0, 3, 2, 1, 2, 2], [], [(3, true)]⟩,
  ⟨[0, 1, 1, 2, 1, 3, 2, 1, 0, 2, 1, 3, 2, 2], [], [(13, false), (13, false), (12, false), (11, false)]⟩,
  ⟨[0, 1, 1, 2, 1, 3, 2, 1, 0, 2, 1, 2, 2, 3], [], [(13, false), (13, false), (13, false), (13, false), (12,
    false)]⟩,
  ⟨[0, 1, 1, 1, 2, 3, 2, 1, 0, 2, 1, 3, 2, 2], [], [(13, false), (13, false), (12, false), (11, false)]⟩,
  ⟨[0, 1, 1, 1, 2, 3, 2, 1, 0, 2, 1, 2, 3, 2], [], [(13, false), (13, false), (13, false), (13, false), (12,
    false)]⟩,
  ⟨[0, 1, 1, 1, 3, 2, 1, 0, 2, 3, 2, 1, 2, 2], [], [(4, true)]⟩,
  ⟨[0, 1, 1, 1, 2, 1, 0, 3, 2, 2, 1, 2, 3, 2], [], [(13, false), (13, false), (13, false), (13, false), (10,
    false)]⟩,
  ⟨[0, 1, 1, 1, 2, 1, 0, 2, 3, 2, 1, 2, 2, 3], [], [(13, false), (13, false), (13, false), (13, false), (10,
    false)]⟩,
  ⟨[0, 1, 1, 1, 2, 1, 0, 3, 2, 1, 2, 2, 3, 2], [], [(13, false), (13, false), (13, false), (13, false), (13,
    false), (11, false)]⟩,
  ⟨[0, 1, 1, 2, 2, 2, 1, 0, 3, 2, 1, 2, 1, 3], [.reflect], [(0, true), (0, true), (0, true), (9, false)]⟩,
  ⟨[0, 1, 1, 2, 3, 2, 1, 0, 2, 2, 1, 3, 2, 1], [.reflect, .reverse], [(0, true), (0, true), (1, true), (3,
    true)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem routes0_checked : routes0.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel


end Jones.FourteenCrossing.FiveFrontier2552
