import Proofs.SymmetricCyclicProjectionReplay

namespace Jones.FourteenCrossing.FiveFrontier3533

open AdjacentProjection

def routes9 : List SymmetricCyclicRoute := [
  ⟨[0, 0, 1, 1, 0, 1, 3, 2, 1, 1, 3, 3, 2, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 1, 3, 3, 2, 1, 1, 2, 3, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 1, 3, 2, 1, 1, 3, 2, 2, 3], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 1, 2, 1, 1, 3, 3, 2, 2, 3], [.reflect, .reverse], [(0, true), (0, true), (0, true), (2,
    true), (2, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 1, 3, 2, 1, 1, 2, 3, 2, 3], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 1, 2, 1, 1, 3, 2, 2, 3, 3], [.reflect], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (0, true), (7, false), (7, false)]⟩,
  ⟨[0, 0, 1, 1, 0, 1, 1, 3, 2, 1, 3, 3, 2, 2], [], [(7, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 1, 1, 3, 3, 2, 1, 2, 3, 2], [], [(7, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 1, 1, 3, 2, 1, 3, 2, 2, 3], [], [(7, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 1, 1, 2, 1, 3, 3, 2, 2, 3], [.reflect, .reverse], [(0, true), (0, true), (0, true), (2,
    true)]⟩,
  ⟨[0, 0, 1, 1, 0, 1, 1, 3, 2, 1, 2, 3, 2, 3], [], [(7, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 1, 1, 2, 1, 3, 2, 2, 3, 3], [.reflect], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (0, true), (0, true), (6, false), (6, false)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 3, 3, 2, 1, 2, 1, 1, 1], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 3, 2, 2, 1, 3, 2, 1, 1, 1], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 3, 2, 1, 3, 3, 2, 1, 1, 1], [.reflect, .reverse], [(0, true), (0, true), (0, true), (0,
    true), (2, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 3, 2, 1, 2, 1, 1, 1, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 2, 1, 3, 2, 1, 1, 1, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 3, 2, 1, 2, 1, 1, 1, 3, 3], [.reflect], [(0, true), (0, true), (0, true), (7, false), (7,
    false)]⟩,
  ⟨[0, 0, 1, 0, 2, 2, 1, 3, 2, 1, 1, 1, 3, 3], [.reflect, .reverse], [(2, true), (2, true), (2, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 3, 3, 2, 2, 1, 1, 1], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 3, 2, 1, 2, 3, 2, 1, 1, 1], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 3, 2, 2, 1, 1, 1, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 2, 3, 2, 1, 1, 1, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 1, 3, 2, 2, 1, 1, 1, 3, 3], [.reflect], [(0, true), (0, true), (0, true), (2, true), (6,
    false), (6, false)]⟩,
  ⟨[0, 0, 1, 0, 2, 1, 2, 3, 2, 1, 1, 1, 3, 3], [.reflect, .reverse], [(2, true), (2, true), (2, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 3, 3, 2, 1, 1, 2, 1, 1], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 3, 2, 2, 1, 1, 3, 2, 1, 1], [], [(4, true)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem routes9_checked : routes9.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel


end Jones.FourteenCrossing.FiveFrontier3533
