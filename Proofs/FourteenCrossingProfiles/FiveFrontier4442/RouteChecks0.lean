import Proofs.SymmetricCyclicProjectionReplay

namespace Jones.FourteenCrossing.FiveFrontier4442

open AdjacentProjection

def routes0 : List SymmetricCyclicRoute := [
  ⟨[0, 1, 0, 2, 1, 0, 2, 3, 2, 1, 0, 1, 2, 3], [], [(13, false), (13, false), (13, false), (13, false), (13,
    false), (10, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 0, 2, 2, 1, 0, 1, 3, 2, 3], [], [(13, false), (13, false), (12, false), (12, false), (12,
    false), (10, false)]⟩,
  ⟨[0, 1, 0, 1, 0, 2, 3, 2, 2, 1, 0, 1, 2, 3], [], [(13, false), (13, false), (13, false), (13, false), (13,
    false), (8, false)]⟩,
  ⟨[0, 1, 0, 1, 0, 2, 2, 2, 1, 0, 1, 3, 2, 3], [], [(13, false), (13, false), (12, false), (12, false), (12,
    false), (8, false)]⟩,
  ⟨[0, 1, 0, 1, 0, 2, 2, 1, 0, 2, 1, 3, 2, 3], [.reverse], [(0, true), (12, false), (12, false), (12, false),
    (12, false), (10, false)]⟩,
  ⟨[0, 1, 0, 1, 0, 2, 1, 0, 3, 2, 2, 1, 2, 3], [.reverse], [(0, true), (12, false), (12, false), (12, false),
    (12, false), (10, false)]⟩,
  ⟨[0, 1, 0, 1, 0, 1, 0, 2, 3, 2, 2, 1, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (1, true), (1,
    true), (1, true), (1, true), (7, true)]⟩,
  ⟨[0, 1, 0, 1, 0, 1, 0, 2, 2, 2, 1, 3, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (1, true), (1,
    true), (1, true), (1, true), (7, true)]⟩,
  ⟨[0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 1, 2, 2, 3], [], [(0, true), (0, true), (1, true), (3, true)]⟩,
  ⟨[0, 1, 0, 1, 0, 2, 2, 1, 0, 1, 3, 2, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (4, true), (9,
    false)]⟩,
  ⟨[0, 1, 0, 1, 0, 2, 3, 2, 1, 0, 1, 2, 2, 3], [], [(0, true), (0, true), (0, true), (0, true), (1, true), (1,
    true), (1, true)]⟩,
  ⟨[0, 1, 0, 1, 0, 1, 0, 2, 3, 2, 1, 2, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (1,
    true), (1, true), (1, true), (7, true)]⟩,
  ⟨[0, 1, 0, 1, 0, 2, 1, 0, 1, 3, 2, 3, 2, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (4,
    true), (8, false)]⟩,
  ⟨[0, 0, 2, 2, 1, 2, 1, 0, 1, 0, 1, 3, 2, 3], [], [(2, true)]⟩,
  ⟨[0, 0, 2, 1, 3, 2, 2, 1, 0, 1, 0, 1, 2, 3], [], [(2, true)]⟩,
  ⟨[0, 0, 2, 1, 2, 2, 1, 0, 1, 0, 1, 3, 2, 3], [], [(2, true)]⟩,
  ⟨[0, 0, 1, 3, 2, 3, 2, 2, 1, 0, 1, 0, 1, 2], [], [(3, true)]⟩,
  ⟨[0, 0, 1, 2, 3, 2, 3, 2, 1, 0, 1, 0, 1, 2], [.reverse], [(0, true), (12, false), (12, false)]⟩,
  ⟨[0, 0, 1, 3, 2, 2, 2, 1, 0, 1, 0, 1, 3, 2], [], [(3, true)]⟩,
  ⟨[0, 0, 1, 2, 2, 3, 2, 1, 0, 1, 0, 1, 3, 2], [.reverse], [(0, true), (12, false), (12, false)]⟩,
  ⟨[0, 0, 1, 2, 3, 2, 2, 1, 0, 1, 0, 1, 2, 3], [.reverse], [(0, true), (0, true), (11, false), (11, false)]⟩,
  ⟨[0, 0, 1, 2, 2, 2, 1, 0, 1, 0, 1, 3, 2, 3], [.reverse], [(0, true), (0, true), (11, false), (11, false)]⟩,
  ⟨[0, 0, 2, 2, 1, 1, 0, 2, 1, 0, 1, 3, 2, 3], [], [(2, true)]⟩,
  ⟨[0, 0, 2, 1, 2, 1, 0, 3, 2, 1, 0, 1, 2, 3], [], [(2, true)]⟩,
  ⟨[0, 0, 1, 3, 2, 2, 1, 0, 2, 1, 0, 1, 3, 2], [], [(3, true)]⟩,
  ⟨[0, 0, 1, 2, 3, 2, 1, 0, 2, 1, 0, 1, 3, 2], [.reverse], [(0, true), (12, false), (12, false)]⟩,
  ⟨[0, 0, 1, 2, 2, 1, 0, 3, 2, 1, 0, 1, 3, 2], [.reverse], [(0, true), (12, false), (12, false)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem routes0_checked : routes0.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel


end Jones.FourteenCrossing.FiveFrontier4442
