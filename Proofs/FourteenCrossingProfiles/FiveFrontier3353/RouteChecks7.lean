import Proofs.SymmetricCyclicProjectionReplay

namespace Jones.FourteenCrossing.FiveFrontier3353

open AdjacentProjection

def routes7 : List SymmetricCyclicRoute := [
  ⟨[0, 0, 1, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (9,
    false), (9, false)]⟩,
  ⟨[0, 0, 1, 3, 2, 1, 0, 3, 2, 1, 2, 2, 3, 2], [], [(3, true)]⟩,
  ⟨[0, 0, 1, 2, 1, 0, 3, 2, 1, 2, 3, 2, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (8, false), (8, false)]⟩,
  ⟨[0, 0, 1, 2, 1, 0, 3, 2, 1, 3, 2, 2, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (9,
    false), (9, false)]⟩,
  ⟨[0, 0, 1, 2, 1, 0, 3, 2, 1, 2, 2, 3, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (8, false), (8, false)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 2, 2, 1, 3, 3, 2, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 2, 3, 2, 1, 3, 3, 2, 2, 2], [.reverse], [(0, true), (0, true), (0, true), (10, false), (10,
    false)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 3, 2, 2, 1, 2, 3, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 2, 3, 2, 1, 2, 3, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 2, 3, 3, 2, 1, 2, 3, 2, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (9,
    false), (9, false)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 2, 2, 1, 3, 2, 3, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 2, 2, 1, 2, 3, 3, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 2, 3, 2, 1, 2, 3, 3, 2, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (8, false), (8, false)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 3, 2, 2, 1, 2, 2, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 2, 3, 3, 2, 1, 2, 2, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (9,
    false), (9, false)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 2, 2, 1, 3, 2, 2, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 2, 3, 2, 1, 3, 2, 2, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (9,
    false), (9, false)]⟩,
  ⟨[0, 0, 1, 1, 0, 2, 3, 2, 1, 2, 3, 2, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (8, false), (8, false)]⟩,
  ⟨[0, 0, 1, 1, 0, 2, 3, 2, 1, 2, 2, 3, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (8, false), (8, false)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 2, 3, 2, 1, 2, 2, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 2, 2, 1, 3, 2, 2, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 2, 2, 1, 3, 3, 2, 2, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (9,
    false), (9, false)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 2, 2, 1, 2, 3, 2, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 2, 3, 2, 1, 2, 3, 2, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (8, false), (8, false)]⟩,
  ⟨[0, 0, 1, 1, 0, 2, 2, 1, 3, 2, 3, 2, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (8, false), (8, false)]⟩,
  ⟨[0, 0, 1, 1, 0, 2, 2, 1, 2, 3, 3, 2, 2, 3], [.reflect], [(0, true), (0, true), (11, false), (11, false),
    (11, false), (11, false), (11, false)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 2, 2, 1, 2, 2, 3, 2, 3], [], [(5, true)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem routes7_checked : routes7.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel


end Jones.FourteenCrossing.FiveFrontier3353
