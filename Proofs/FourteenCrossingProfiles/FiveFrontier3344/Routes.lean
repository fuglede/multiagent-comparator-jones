import Proofs.SymmetricCyclicProjectionReplay

namespace Jones.FourteenCrossing.FiveFrontier3344

open AdjacentProjection

def routes0 : List SymmetricCyclicRoute := [
  ⟨[0, 0, 2, 1, 3, 2, 3, 2, 1, 0, 1, 3, 2, 3], [], [(2, true)]⟩,
  ⟨[0, 0, 1, 3, 2, 3, 2, 3, 2, 1, 0, 1, 3, 2], [], [(3, true)]⟩,
  ⟨[0, 0, 1, 2, 3, 2, 3, 2, 1, 0, 1, 3, 3, 2], [.reflect], [(0, true), (0, true), (11, false), (8, false), (8,
    false)]⟩,
  ⟨[0, 0, 1, 3, 2, 3, 2, 3, 2, 1, 0, 1, 2, 3], [], [(3, true)]⟩,
  ⟨[0, 0, 1, 3, 2, 2, 3, 2, 1, 0, 1, 3, 2, 3], [], [(3, true)]⟩,
  ⟨[0, 0, 1, 2, 3, 2, 3, 2, 1, 0, 1, 3, 2, 3], [.reverse], [(0, true), (0, true), (11, false), (11, false)]⟩,
  ⟨[0, 0, 1, 3, 2, 3, 2, 1, 0, 2, 1, 3, 2, 3], [], [(3, true)]⟩,
  ⟨[0, 0, 1, 3, 2, 2, 1, 0, 3, 2, 1, 3, 2, 3], [], [(3, true)]⟩,
  ⟨[0, 0, 2, 1, 1, 0, 3, 2, 3, 2, 1, 3, 2, 3], [], [(2, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 2, 3, 2, 3, 2, 1, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 2, 3, 2, 3, 2, 1, 3, 3, 2], [.reverse], [(0, true), (12, false), (12, false)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 2, 3, 2, 3, 2, 1, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 2, 2, 3, 2, 1, 3, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 2, 3, 2, 3, 2, 1, 3, 2, 3], [.reverse], [(0, true), (0, true), (11, false), (11, false)]⟩,
  ⟨[0, 0, 1, 1, 0, 2, 3, 2, 3, 2, 1, 2, 3, 3], [.reflect], [(0, true), (0, true), (0, true), (0, true), (9,
    false), (9, false)]⟩,
  ⟨[0, 0, 2, 1, 3, 2, 1, 0, 1, 3, 2, 3, 2, 3], [], [(2, true)]⟩,
  ⟨[0, 0, 1, 3, 2, 3, 2, 1, 0, 1, 3, 2, 3, 2], [], [(3, true)]⟩,
  ⟨[0, 0, 1, 3, 2, 3, 2, 1, 0, 1, 3, 2, 2, 3], [], [(3, true)]⟩,
  ⟨[0, 0, 1, 3, 2, 2, 1, 0, 1, 3, 2, 3, 2, 3], [], [(3, true)]⟩,
  ⟨[0, 0, 1, 2, 3, 2, 1, 0, 1, 3, 2, 3, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (9,
    false), (9, false)]⟩,
  ⟨[0, 0, 2, 1, 1, 0, 3, 2, 1, 3, 2, 3, 2, 3], [], [(2, true)]⟩,
  ⟨[0, 0, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2, 2, 3], [], [(3, true)]⟩,
  ⟨[0, 0, 1, 3, 2, 1, 0, 3, 2, 1, 2, 3, 2, 3], [], [(3, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 2, 3, 2, 1, 3, 3, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 2, 3, 2, 1, 3, 2, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 2, 3, 2, 1, 3, 2, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 2, 3, 2, 1, 3, 3, 2, 2, 3], [.reflect], [(0, true), (0, true), (11, false), (11, false),
    (11, false), (9, false), (9, false)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem routes0_checked : routes0.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel

def routes1 : List SymmetricCyclicRoute := [
  ⟨[0, 0, 1, 1, 0, 3, 2, 2, 1, 3, 2, 3, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 2, 3, 2, 1, 3, 2, 3, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (9,
    false), (9, false)]⟩,
  ⟨[0, 0, 1, 3, 2, 1, 0, 1, 3, 2, 3, 2, 3, 2], [], [(3, true)]⟩,
  ⟨[0, 0, 1, 3, 2, 1, 0, 1, 3, 2, 3, 2, 2, 3], [], [(3, true)]⟩,
  ⟨[0, 0, 1, 3, 2, 1, 0, 1, 2, 3, 2, 3, 2, 3], [], [(3, true)]⟩,
  ⟨[0, 0, 1, 2, 1, 0, 1, 3, 2, 3, 2, 3, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (0, true), (7, false), (7, false)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 3, 2, 1, 2, 3, 2, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 2, 1, 3, 2, 3, 2, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 2, 1, 3, 2, 3, 2, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 3, 2, 1, 2, 3, 2, 3, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 1, 0, 2, 1, 3, 2, 3, 2, 3, 2, 3], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (0, true), (7, false), (7, false)]⟩,
  ⟨[0, 0, 1, 0, 3, 3, 2, 2, 3, 2, 1, 3, 2, 1], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 3, 2, 3, 2, 1, 3, 2, 1], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 3, 2, 3, 2, 1, 3, 3, 2, 1], [.reflect, .reverse], [(0, true), (0, true), (2, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 3, 2, 3, 2, 1, 2, 1, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 3, 3, 2, 2, 1, 3, 2, 1, 3], [.reflect, .reverse], [(13, false), (13, false), (13, false),
    (12, false), (12, false), (12, false)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 2, 3, 2, 1, 3, 2, 1, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 3, 2, 3, 2, 1, 2, 1, 3, 3], [.reflect], [(0, true), (0, true), (0, true), (9, false), (9,
    false)]⟩,
  ⟨[0, 0, 1, 0, 2, 2, 3, 2, 1, 3, 2, 1, 3, 3], [.reflect, .reverse], [(2, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 3, 2, 1, 3, 3, 2, 2, 1], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 3, 2, 2, 1, 3, 2, 3, 2, 1], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 3, 2, 1, 3, 2, 3, 2, 1], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 3, 2, 1, 3, 2, 2, 1, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 3, 2, 1, 3, 3, 2, 2, 1, 3], [.reflect, .reverse], [(0, true), (0, true), (0, true), (0,
    true), (2, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 3, 3, 2, 1, 2, 3, 2, 1, 3], [.reflect, .reverse], [(13, false), (13, false), (13, false),
    (12, false), (12, false), (12, false)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 2, 1, 3, 2, 3, 2, 1, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 3, 2, 1, 3, 2, 2, 1, 3, 3], [.reflect], [(0, true), (0, true), (0, true), (9, false), (9,
    false)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem routes1_checked : routes1.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel

def routes2 : List SymmetricCyclicRoute := [
  ⟨[0, 0, 1, 0, 2, 2, 1, 3, 2, 3, 2, 1, 3, 3], [.reflect, .reverse], [(2, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 3, 3, 2, 2, 3, 2, 1], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 3, 2, 1, 2, 3, 2, 3, 2, 1], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 3, 2, 3, 2, 3, 2, 1], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 3, 2, 3, 2, 2, 1, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 2, 3, 2, 3, 2, 1, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 1, 3, 2, 3, 2, 2, 1, 3, 3], [.reflect], [(0, true), (0, true), (0, true), (2, true), (8,
    false), (8, false)]⟩,
  ⟨[0, 0, 1, 0, 2, 1, 2, 3, 2, 3, 2, 1, 3, 3], [.reflect, .reverse], [(2, true)]⟩,
  ⟨[0, 0, 2, 3, 2, 1, 0, 3, 2, 1, 1, 3, 2, 3], [], [(2, true), (2, true)]⟩,
  ⟨[0, 0, 2, 1, 0, 3, 2, 3, 2, 1, 1, 3, 2, 3], [], [(2, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 3, 2, 2, 3, 2, 1, 1, 3, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 3, 2, 3, 2, 1, 1, 3, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 3, 2, 2, 1, 1, 3, 3, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 3, 2, 3, 2, 1, 1, 3, 3, 2], [.reflect, .reverse], [(0, true), (2, true), (2, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 3, 2, 3, 2, 1, 1, 2, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 3, 3, 2, 2, 1, 1, 3, 2, 3], [.reflect, .reverse], [(13, false), (13, false), (13, false),
    (12, false), (12, false), (12, false)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 2, 3, 2, 1, 1, 3, 2, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 3, 2, 2, 1, 1, 3, 3, 2, 3], [.reflect], [(0, true), (0, true), (11, false), (11, false),
    (8, false), (8, false)]⟩,
  ⟨[0, 0, 1, 0, 2, 3, 2, 3, 2, 1, 1, 2, 3, 3], [.reflect], [(0, true), (0, true), (0, true), (10, false), (10,
    false)]⟩,
  ⟨[0, 0, 2, 3, 2, 1, 0, 1, 3, 2, 1, 3, 2, 3], [], [(2, true), (2, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 3, 2, 2, 1, 3, 2, 1, 3, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 3, 2, 1, 2, 1, 3, 2, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 3, 3, 2, 1, 2, 1, 3, 2, 3], [.reflect, .reverse], [(13, false), (13, false), (13, false),
    (12, false), (12, false), (12, false)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 2, 1, 3, 2, 1, 3, 2, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 2, 1, 0, 1, 3, 2, 3, 2, 1, 3, 2, 3], [], [(2, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 3, 3, 2, 2, 1, 3, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 3, 2, 2, 1, 3, 3, 2], [], [(4, true)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem routes2_checked : routes2.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel

def routes3 : List SymmetricCyclicRoute := [
  ⟨[0, 0, 1, 0, 3, 2, 1, 2, 3, 2, 1, 3, 3, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 1, 3, 3, 2, 2, 1, 3, 2, 3], [.reflect, .reverse], [(13, false), (13, false), (13, false),
    (12, false), (11, false), (11, false)]⟩,
  ⟨[0, 0, 1, 0, 2, 1, 3, 2, 2, 1, 3, 3, 2, 3], [.reflect], [(0, true), (0, true), (11, false), (11, false),
    (10, false), (10, false)]⟩,
  ⟨[0, 0, 1, 0, 2, 1, 2, 3, 2, 1, 3, 3, 2, 3], [.reflect, .reverse], [(0, true), (0, true), (2, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 2, 3, 3, 2, 2, 1, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 3, 2, 2, 3, 2, 1, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 2, 3, 2, 3, 2, 1, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 2, 2, 3, 3, 2, 1, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 2, 3, 2, 2, 1, 3, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 2, 3, 2, 3, 2, 1, 3, 3, 2], [.reflect, .reverse], [(0, true), (2, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 2, 3, 2, 3, 2, 1, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 2, 2, 3, 2, 1, 3, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 2, 3, 2, 3, 2, 1, 2, 3, 3], [.reflect], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (8, false), (8, false)]⟩,
  ⟨[0, 0, 2, 1, 0, 3, 2, 1, 1, 3, 2, 3, 2, 3], [], [(2, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 3, 2, 1, 1, 3, 3, 2, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 3, 2, 2, 1, 1, 3, 2, 3, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 3, 2, 1, 1, 3, 2, 3, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 3, 2, 1, 1, 2, 3, 3, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 3, 2, 1, 1, 3, 2, 2, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 3, 2, 1, 1, 3, 3, 2, 2, 3], [.reflect, .reverse], [(0, true), (0, true), (0, true), (2,
    true), (2, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 3, 3, 2, 1, 1, 2, 3, 2, 3], [.reflect, .reverse], [(13, false), (13, false), (13, false),
    (12, false), (12, false), (12, false)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 2, 1, 1, 3, 2, 3, 2, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 3, 2, 1, 1, 2, 3, 3, 2, 3], [.reflect], [(0, true), (0, true), (11, false), (11, false),
    (11, false), (11, false)]⟩,
  ⟨[0, 0, 1, 0, 2, 3, 2, 1, 1, 3, 2, 2, 3, 3], [.reflect], [(0, true), (0, true), (0, true), (10, false), (10,
    false)]⟩,
  ⟨[0, 0, 2, 1, 0, 1, 3, 2, 1, 3, 2, 3, 2, 3], [], [(2, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 3, 2, 1, 3, 3, 2, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 3, 2, 1, 2, 3, 3, 2], [], [(4, true)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem routes3_checked : routes3.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel

def routes4 : List SymmetricCyclicRoute := [
  ⟨[0, 0, 1, 0, 3, 2, 1, 3, 2, 1, 3, 2, 2, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 1, 3, 2, 1, 3, 3, 2, 2, 3], [.reflect, .reverse], [(0, true), (0, true), (0, true), (2,
    true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 3, 2, 1, 2, 3, 2, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 1, 3, 2, 1, 2, 3, 3, 2, 3], [.reflect], [(0, true), (0, true), (11, false), (11, false),
    (11, false), (11, false)]⟩,
  ⟨[0, 0, 1, 0, 2, 1, 3, 2, 1, 3, 2, 2, 3, 3], [.reflect], [(0, true), (0, true), (0, true), (2, true), (9,
    false), (9, false)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 2, 3, 2, 1, 3, 3, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 2, 3, 3, 2, 1, 2, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 3, 2, 2, 1, 3, 2, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 2, 3, 2, 1, 3, 2, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 2, 3, 2, 1, 2, 3, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 2, 3, 2, 1, 3, 2, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 2, 3, 2, 1, 3, 3, 2, 2, 3], [.reflect, .reverse], [(0, true), (0, true), (0, true), (2,
    true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 2, 2, 1, 3, 2, 3, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 2, 3, 2, 1, 3, 2, 2, 3, 3], [.reflect], [(0, true), (0, true), (0, true), (0, true), (0,
    true), (8, false), (8, false)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 1, 3, 3, 2, 2, 3, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 3, 2, 1, 1, 2, 3, 2, 3, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 1, 3, 2, 3, 2, 3, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 1, 3, 2, 2, 3, 3, 2], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 1, 3, 2, 3, 2, 2, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 1, 1, 3, 3, 2, 2, 3, 2, 3], [.reflect, .reverse], [(13, false), (13, false), (13, false),
    (12, false), (8, false), (8, false)]⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 1, 2, 3, 2, 3, 2, 3], [], [(4, true)]⟩,
  ⟨[0, 0, 1, 0, 2, 1, 1, 3, 2, 2, 3, 3, 2, 3], [.reflect], [(0, true), (0, true), (11, false), (11, false),
    (11, false), (11, false)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 3, 2, 1, 3, 2, 3, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 2, 1, 3, 2, 3, 3, 2, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 2, 1, 3, 3, 2, 2, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 3, 2, 1, 2, 3, 2, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 2, 1, 3, 2, 3, 2, 3, 2], [], [(5, true)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem routes4_checked : routes4.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel

def routes5 : List SymmetricCyclicRoute := [
  ⟨[0, 0, 1, 0, 1, 3, 2, 1, 3, 2, 2, 3, 3, 2], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 2, 1, 3, 2, 3, 2, 2, 3], [], [(5, true)]⟩,
  ⟨[0, 0, 1, 0, 1, 3, 2, 1, 2, 3, 2, 3, 2, 3], [], [(5, true)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem routes5_checked : routes5.all (SymmetricCyclicRoute.check 4) = true := by
  decide +kernel

def routes : List SymmetricCyclicRoute := routes0 ++ routes1 ++ routes2 ++ routes3 ++ routes4 ++ routes5

theorem routes_checked : routes.all (SymmetricCyclicRoute.check 4) = true := by
  simp only [routes, List.all_append, routes0_checked, routes1_checked, routes2_checked, routes3_checked, routes4_checked, routes5_checked]
  rfl

def exclusions : List (List Nat) := routes.map SymmetricCyclicRoute.source

theorem not_minimum_of_exclusion (w : BraidWord 4) (listed : unsigned w ∈ exclusions)
    (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) :
    ¬ IsLeastDetectionOrder w :=
  not_minimum_of_symmetricCyclicRoutes w listed routes_checked knot unit

end Jones.FourteenCrossing.FiveFrontier3344
