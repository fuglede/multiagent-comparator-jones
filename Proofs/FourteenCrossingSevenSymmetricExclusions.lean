import Proofs.SymmetricCyclicProjectionReplay

/-! Seven-strand orders lowered by combining an exposed cycle with symmetry. -/

namespace Jones.FourteenCrossing.SevenSymmetric

open AdjacentProjection

private def routes : List SymmetricCyclicRoute := [
  ⟨[0, 0, 1, 2, 1, 0, 1, 3, 2, 4, 3, 5, 4, 5], [.reverse], [(0, true), (0, true), (0, true), (0, true), (9, false), (9, false)]⟩,
  ⟨[0, 0, 1, 1, 0, 2, 1, 3, 2, 4, 3, 5, 4, 5], [.reverse], [(0, true), (0, true), (0, true), (0, true), (9, false), (9, false)]⟩,
  ⟨[0, 0, 1, 0, 2, 1, 3, 4, 3, 2, 5, 4, 3, 5], [.reverse], [(13, false), (13, false), (13, false), (6, false), (13, false), (7, false), (5, false), (5, false)]⟩,
  ⟨[0, 0, 1, 0, 2, 1, 3, 4, 3, 2, 3, 5, 4, 5], [.reverse], [(0, true), (0, true), (11, false), (11, false), (11, false), (6, false), (11, false), (7, false), (5, false), (5, false)]⟩,
  ⟨[0, 0, 1, 0, 2, 1, 3, 3, 2, 4, 3, 5, 4, 5], [.reverse], [(0, true), (0, true), (11, false), (11, false), (11, false), (6, false), (11, false), (7, false), (5, false), (5, false)]⟩,
  ⟨[0, 0, 1, 0, 2, 1, 3, 2, 4, 5, 4, 3, 5, 4], [.reverse], [(0, true), (4, true), (11, false), (11, false), (11, false), (6, false), (11, false), (7, false), (5, false), (5, false)]⟩,
  ⟨[0, 0, 1, 0, 2, 1, 3, 2, 4, 3, 5, 4, 5, 4], [.reverse], [(0, true), (0, true), (0, true), (4, true), (9, false), (9, false), (9, false), (6, false), (9, false), (7, false), (5, false), (5, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 1, 2, 4, 3, 5, 4, 5], [.reverse], [(0, true), (0, true), (0, true), (10, false), (10, false), (6, false)]⟩,
  ⟨[0, 1, 0, 1, 2, 1, 3, 2, 4, 5, 4, 3, 4, 5], [.reflect], [(0, true), (0, true), (0, true), (0, true), (9, false), (9, false), (9, false), (7, false), (7, false), (7, false), (5, false)]⟩,
  ⟨[0, 1, 0, 2, 2, 1, 3, 2, 4, 3, 2, 5, 4, 5], [.reflect], [(0, true), (0, true), (0, true), (0, true), (8, false), (8, false), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 4, 3, 2, 2, 5, 4, 5], [.reflect], [(0, true), (0, true), (0, true), (3, true), (3, true), (6, false), (6, false), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 4, 3, 2, 5, 4, 3, 2, 5], [.reflect], [(0, true), (0, true), (0, true), (0, true), (5, true), (5, true), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 4, 3, 2, 3, 2, 5, 4, 5], [.reflect], [(0, true), (0, true), (0, true), (9, false), (9, false), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 3, 2, 4, 3, 2, 5, 4, 5], [.reverse], [(13, false), (13, false), (8, false), (13, false), (9, false), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 4, 3, 5, 4, 3, 2, 5], [.reflect], [(0, true), (0, true), (0, true), (0, true), (2, true), (2, true), (2, true), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 4, 3, 3, 2, 5, 4, 5], [.reflect], [(0, true), (0, true), (0, true), (3, true), (3, true), (7, false), (7, false), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 3, 4, 3, 2, 5, 4, 5], [.reverse], [(13, false), (13, false), (11, false), (13, false), (12, false), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 4, 3, 2, 2, 5, 4, 3, 5], [.reflect], [(0, true), (0, true), (0, true), (0, true), (5, true), (5, true), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 4, 3, 2, 2, 3, 5, 4, 5], [.reflect], [(0, true), (0, true), (0, true), (10, false), (10, false), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 3, 2, 2, 4, 3, 5, 4, 5], [.reflect], [(0, true), (0, true), (11, false), (11, false), (6, false), (11, false), (7, false), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 2, 3, 4, 3, 2, 3, 5, 4, 5], [.reflect], [(0, true), (0, true), (0, true), (0, true), (0, true), (0, true), (7, false), (7, false), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 2, 4, 3, 5, 4, 3, 5], [.reflect], [(12, false), (13, false), (13, false), (8, false), (13, false), (9, false), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 4, 5, 4, 3, 2, 5, 4], [.reverse], [(13, false), (13, false), (7, false), (13, false), (8, false), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 4, 5, 4, 3, 2, 4, 5], [.reflect], [(0, true), (0, true), (0, true), (0, true), (8, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 2, 4, 5, 4, 3, 5, 4], [.reflect], [(0, true), (0, true), (11, false), (6, false), (11, false), (7, false), (7, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 2, 4, 5, 4, 3, 4, 5], [.reflect], [(0, true), (0, true), (0, true), (0, true), (9, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 2, 3, 2, 4, 5, 4, 3, 5, 4], [.reflect, .reverse], [(0, true), (1, true)]⟩,
  ⟨[0, 1, 0, 2, 1, 2, 3, 2, 4, 5, 4, 3, 4, 5], [.reflect], [(13, false), (13, false), (13, false), (12, false), (12, false), (12, false), (5, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 4, 3, 5, 4, 3, 3, 5], [.reflect], [(0, true), (0, true), (0, true), (0, true), (2, true), (2, true), (2, true), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 4, 3, 3, 5, 4, 3, 5], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0, true), (3, true), (3, true), (6, false), (6, false), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 3, 4, 3, 5, 4, 3, 5], [.reflect], [(12, false), (13, false), (13, false), (12, false), (13, false), (13, false), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 4, 3, 3, 3, 5, 4, 5], [.reflect], [(0, true), (0, true), (0, true), (3, true), (3, true), (8, false), (8, false), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 4, 5, 4, 3, 4, 3, 5], [.reflect], [(0, true), (0, true), (0, true), (0, true), (8, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 4, 3, 4, 5, 4, 3, 5], [.reverse], [(0, true), (0, true), (0, true), (0, true), (0, true), (0, true), (3, true), (6, false), (6, false), (4, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 4, 3, 5, 4, 3, 4, 5], [.reflect], [(0, true), (0, true), (0, true), (0, true), (2, true), (2, true), (2, true), (6, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 3, 4, 5, 4, 3, 5, 4], [.reflect, .reverse], [(0, true), (1, true)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 3, 4, 5, 4, 3, 4, 5], [.reflect], [(13, false), (13, false), (13, false), (13, false), (13, false), (13, false), (5, false)]⟩,
  ⟨[0, 1, 0, 2, 1, 3, 2, 4, 3, 5, 4, 4, 4, 5], [.reflect], [(0, true), (0, true), (0, true), (0, true), (2, true), (2, true), (2, true), (6, false)]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem routes_checked : routes.all (SymmetricCyclicRoute.check 6) = true := by decide +kernel

def exclusions : List (List Nat) := routes.map SymmetricCyclicRoute.source

theorem not_minimum_of_exclusion (w : BraidWord 6) (listed : unsigned w ∈ exclusions)
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    ¬ IsLeastDetectionOrder w :=
  not_minimum_of_symmetricCyclicRoutes w listed routes_checked knot unit

end Jones.FourteenCrossing.SevenSymmetric
