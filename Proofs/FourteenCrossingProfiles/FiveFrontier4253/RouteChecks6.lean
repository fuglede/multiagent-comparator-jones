import Proofs.SymmetricCyclicProjectionReplay

namespace Jones.FourteenCrossing.FiveFrontier4253

open AdjacentProjection

def routes6 : List SymmetricCyclicRoute := [
  ⟨[0, 0, 0, 1, 0, 3, 2, 2, 1, 2, 3, 3, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 2, 3, 2, 1, 2, 3, 3, 2, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (8, false), (8, false), (8, false)]⟩,
  ⟨[0, 0, 0, 1, 0, 2, 2, 1, 3, 2, 3, 3, 2, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (2, true), (7, false), (7, false), (7, false)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 3, 2, 2, 1, 2, 2, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 2, 2, 1, 3, 2, 2, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 2, 3, 2, 1, 3, 2, 2, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (2,
    true), (8, false), (8, false), (8, false)]⟩,
  ⟨[0, 0, 0, 1, 0, 2, 2, 1, 3, 3, 2, 2, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (2,
    true), (2, true), (7, false), (7, false), (7, false)]⟩,
  ⟨[0, 0, 0, 1, 0, 2, 2, 1, 2, 3, 3, 2, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (0, true), (7, false), (7, false), (7, false)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 2, 2, 1, 2, 2, 3, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 2, 2, 1, 3, 2, 2, 3, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (2, true), (7, false), (7, false), (7, false)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 2, 3, 2, 1, 2, 2, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 2, 2, 1, 3, 2, 2, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 2, 2, 1, 3, 3, 2, 2, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (2,
    true), (2, true), (7, false), (7, false), (7, false)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 2, 2, 1, 2, 3, 2, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 2, 2, 1, 3, 2, 3, 2, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (2, true), (7, false), (7, false), (7, false)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 2, 2, 1, 2, 2, 3, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 3, 2, 1, 3, 2, 2, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 2, 1, 3, 3, 2, 2, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 3, 2, 1, 2, 3, 2, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 2, 1, 3, 3, 2, 3, 2, 2, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (2, true), (2, true), (6, false), (6, false), (6, false)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 2, 1, 2, 3, 3, 2, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 2, 1, 3, 2, 3, 3, 2, 2, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (0, true), (2, true), (6, false), (6, false), (6, false)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 3, 2, 1, 2, 2, 3, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 2, 1, 3, 2, 2, 3, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 2, 1, 3, 3, 2, 2, 3, 2, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (2, true), (2, true), (6, false), (6, false), (6, false)]⟩,
  ⟨[0, 0, 0, 1, 0, 3, 2, 1, 2, 3, 2, 3, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 2, 1, 2, 3, 3, 2, 3, 2, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (0, true), (0, true), (6, false), (6, false), (6, false)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem routes6_checked : routes6.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel


end Jones.FourteenCrossing.FiveFrontier4253
