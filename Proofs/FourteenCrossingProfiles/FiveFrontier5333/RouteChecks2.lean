import Proofs.SymmetricCyclicProjectionReplay

namespace Jones.FourteenCrossing.FiveFrontier5333

open AdjacentProjection

def routes4 : List SymmetricCyclicRoute := [
  ⟨[0, 0, 0, 0, 1, 2, 3, 2, 1, 0, 1, 3, 3, 2], [.reverse], [(0, true), (12, false), (12, false), (12, false),
    (12, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 2, 3, 3, 2, 1, 0, 1, 2, 3], [.reverse], [(0, true), (0, true), (11, false), (11, false),
    (11, false), (11, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 3, 2, 2, 1, 0, 1, 3, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 2, 2, 1, 0, 1, 3, 3, 2, 3], [.reverse], [(0, true), (0, true), (11, false), (11, false),
    (11, false), (11, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 3], [.reverse], [(0, true), (0, true), (0, true), (10, false), (10,
    false), (10, false), (10, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 2, 2, 1, 0, 1, 3, 2, 3, 3], [.reverse], [(0, true), (0, true), (0, true), (10, false), (10,
    false), (10, false), (10, false)]⟩,
  ⟨[0, 0, 0, 0, 2, 1, 1, 0, 3, 3, 2, 1, 2, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 0, 0, 2, 1, 1, 0, 2, 1, 3, 3, 2, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 0, 0, 2, 1, 1, 0, 3, 2, 1, 2, 3, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 0, 0, 2, 1, 1, 0, 2, 1, 3, 2, 3, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 2, 1, 0, 3, 2, 1, 3, 2, 3], [.reverse], [(0, true), (0, true), (11, false), (11, false),
    (11, false), (11, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 3, 3, 2, 3, 2, 1, 2], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 3, 2, 3, 3, 2, 1, 2], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 3, 3, 2, 2, 1, 3, 2], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 2, 3, 3, 2, 1, 3, 2], [.reverse], [(0, true), (12, false), (12, false), (12, false),
    (12, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 3, 2, 2, 1, 3, 3, 2], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 2, 3, 2, 1, 3, 3, 2], [.reverse], [(0, true), (12, false), (12, false), (12, false),
    (12, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 3, 2, 3, 2, 1, 2, 3], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 2, 3, 3, 2, 1, 2, 3], [.reverse], [(0, true), (0, true), (11, false), (11, false),
    (11, false), (11, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 3, 2, 2, 1, 3, 2, 3], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 2, 2, 1, 3, 3, 2, 3], [.reverse], [(0, true), (0, true), (11, false), (11, false),
    (11, false), (11, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 2, 3, 2, 1, 2, 3, 3], [.reverse], [(0, true), (0, true), (0, true), (10, false), (10,
    false), (10, false), (10, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 2, 2, 1, 3, 2, 3, 3], [.reverse], [(0, true), (0, true), (0, true), (10, false), (10,
    false), (10, false), (10, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 3, 3, 2, 1, 0, 1, 3, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 3, 2, 1, 0, 1, 3, 3, 2, 2], [], [(5, true)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem routes4_checked : routes4.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel

def routes5 : List SymmetricCyclicRoute := [
  ⟨[0, 0, 0, 0, 1, 3, 3, 2, 1, 0, 1, 2, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 2, 1, 0, 1, 3, 3, 2, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (10, false), (10,
    false), (10, false), (10, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 3, 2, 1, 0, 1, 2, 3, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 2, 1, 0, 1, 3, 2, 3, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (9,
    false), (9, false), (9, false), (9, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 3, 2, 1, 0, 1, 3, 2, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 2, 1, 0, 1, 3, 3, 2, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (10, false), (10,
    false), (10, false), (10, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 3, 2, 1, 0, 1, 2, 3, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 2, 1, 0, 1, 2, 3, 3, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (8, false), (8, false), (8, false), (8, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 2, 1, 0, 1, 3, 2, 2, 3, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (9,
    false), (9, false), (9, false), (9, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 2, 1, 0, 1, 2, 3, 2, 3, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (8, false), (8, false), (8, false), (8, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 3, 3, 2, 1, 3, 2, 2], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 3, 2, 1, 3, 3, 2, 2], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 3, 3, 2, 1, 2, 3, 2], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 2, 1, 3, 3, 2, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (10, false), (10,
    false), (10, false), (10, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 3, 2, 1, 2, 3, 3, 2], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 2, 1, 3, 2, 3, 3, 2], [.reverse], [(0, true), (0, true), (0, true), (0, true), (9,
    false), (9, false), (9, false), (9, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 3, 2, 1, 3, 2, 2, 3], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 2, 1, 3, 3, 2, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (10, false), (10,
    false), (10, false), (10, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 3, 2, 1, 2, 3, 2, 3], [], [(7, true)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 2, 1, 2, 3, 3, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (8, false), (8, false), (8, false), (8, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 2, 1, 3, 2, 2, 3, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (9,
    false), (9, false), (9, false), (9, false)]⟩,
  ⟨[0, 0, 0, 0, 1, 1, 0, 2, 1, 2, 3, 2, 3, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (8, false), (8, false), (8, false), (8, false)]⟩,
  ⟨[0, 0, 0, 1, 0, 0, 3, 3, 2, 3, 2, 1, 2, 1], [], [(6, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 0, 3, 2, 3, 3, 2, 1, 2, 1], [], [(6, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 0, 3, 3, 2, 2, 1, 3, 2, 1], [], [(6, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 0, 3, 2, 2, 1, 3, 3, 2, 1], [], [(6, true)]⟩,
  ⟨[0, 0, 0, 1, 0, 0, 3, 2, 3, 2, 1, 2, 1, 3], [], [(6, true)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem routes5_checked : routes5.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel


end Jones.FourteenCrossing.FiveFrontier5333
