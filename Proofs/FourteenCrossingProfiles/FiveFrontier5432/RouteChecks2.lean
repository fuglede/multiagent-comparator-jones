import Proofs.SymmetricCyclicProjectionReplay

namespace Jones.FourteenCrossing.FiveFrontier5432

open AdjacentProjection

def routes2 : List SymmetricCyclicRoute := [
  ⟨[0, 0, 1, 0, 1, 0, 3, 2, 1, 0, 1, 2, 3, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 0, 2, 1, 0, 1, 3, 2, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (4, true), (9,
    false), (9, false)]⟩,
  ⟨[0, 0, 0, 2, 1, 1, 0, 1, 0, 3, 2, 1, 2, 3], [], [(3, true)]⟩,
  ⟨[0, 0, 0, 2, 1, 1, 0, 1, 0, 2, 1, 3, 2, 3], [], [(3, true)]⟩,
  ⟨[0, 0, 0, 1, 3, 2, 1, 0, 1, 0, 3, 2, 1, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 0, 1, 3, 2, 1, 0, 1, 0, 2, 1, 3, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 0, 1, 2, 1, 0, 1, 0, 3, 2, 1, 2, 3], [.reverse], [(0, true), (0, true), (11, false), (11, false),
    (11, false)]⟩,
  ⟨[0, 0, 0, 1, 2, 1, 0, 1, 0, 2, 1, 3, 2, 3], [.reverse], [(0, true), (0, true), (11, false), (11, false),
    (11, false)]⟩,
  ⟨[0, 0, 0, 1, 1, 0, 3, 2, 1, 0, 3, 2, 1, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 0, 1, 1, 0, 3, 2, 1, 0, 2, 1, 3, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 0, 1, 1, 0, 2, 1, 0, 3, 2, 1, 2, 3], [.reverse], [(0, true), (0, true), (11, false), (11, false),
    (11, false)]⟩,
  ⟨[0, 0, 0, 1, 1, 0, 2, 1, 0, 2, 1, 3, 2, 3], [.reverse], [(0, true), (0, true), (11, false), (11, false),
    (11, false)]⟩,
  ⟨[0, 0, 0, 1, 1, 0, 1, 0, 3, 2, 3, 2, 1, 2], [], [(8, true)]⟩,
  ⟨[0, 0, 0, 1, 1, 0, 1, 0, 2, 3, 2, 1, 3, 2], [.reverse], [(0, true), (12, false), (12, false), (12, false)]⟩,
  ⟨[0, 0, 0, 1, 1, 0, 1, 0, 2, 3, 2, 1, 2, 3], [.reverse], [(0, true), (0, true), (11, false), (11, false),
    (11, false)]⟩,
  ⟨[0, 0, 0, 1, 1, 0, 1, 0, 3, 2, 1, 2, 3, 2], [], [(8, true)]⟩,
  ⟨[0, 0, 0, 1, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (10, false), (10,
    false), (10, false)]⟩,
  ⟨[0, 0, 0, 1, 1, 0, 1, 0, 2, 1, 2, 3, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (9,
    false), (9, false), (9, false)]⟩,
  ⟨[0, 0, 1, 0, 0, 2, 3, 2, 1, 1, 0, 1, 2, 3], [.reverse], [(0, true), (12, false), (12, false), (12, false),
    (9, false), (9, false)]⟩,
  ⟨[0, 0, 1, 0, 0, 2, 1, 2, 1, 0, 1, 3, 2, 3], [.reverse], [(0, true), (12, false), (12, false), (12, false),
    (11, false), (11, false)]⟩,
  ⟨[0, 0, 1, 0, 0, 2, 1, 1, 0, 3, 2, 1, 2, 3], [.reverse], [(0, true), (12, false), (12, false), (12, false),
    (10, false), (10, false)]⟩,
  ⟨[0, 0, 1, 0, 0, 1, 3, 2, 1, 0, 3, 2, 1, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 0, 0, 1, 3, 2, 1, 0, 2, 1, 3, 2], [], [(6, true)]⟩,
  ⟨[0, 0, 1, 0, 0, 1, 1, 0, 3, 2, 3, 2, 1, 2], [], [(8, true)]⟩,
  ⟨[0, 0, 1, 0, 0, 1, 1, 0, 3, 2, 1, 2, 3, 2], [], [(8, true)]⟩,
  ⟨[0, 0, 0, 2, 1, 0, 3, 2, 1, 1, 0, 1, 2, 3], [], [(3, true)]⟩,
  ⟨[0, 0, 0, 2, 1, 0, 2, 1, 1, 0, 1, 3, 2, 3], [], [(3, true)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem routes2_checked : routes2.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel


end Jones.FourteenCrossing.FiveFrontier5432
