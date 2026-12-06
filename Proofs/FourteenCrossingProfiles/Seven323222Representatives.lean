import Proofs.FourteenCrossingSymmetryCover

/-! Two representatives suffice for the seven-strand 3, 2, 3, 2, 2, 2 profile. -/

namespace Jones.FourteenCrossing.Seven323222

open AdjacentProjection ThirteenCrossing

def first : List Nat := [0, 0, 2, 1, 0, 5, 4, 3, 2, 1, 2, 5, 4, 3]
def second : List Nat := [0, 0, 1, 0, 5, 4, 3, 2, 5, 4, 3, 2, 1, 2]

def representatives : List (List Nat) := [first,second]

private def routes : List SymmetryRoute := [
  ⟨first, [], first⟩,
  ⟨[0, 0, 2, 1, 0, 4, 3, 2, 1, 2, 5, 4, 3, 5], [.rotate 13, .commute first], first⟩,
  ⟨[0, 0, 2, 1, 0, 3, 2, 1, 2, 5, 4, 3, 5, 4], [.rotate 12, .commute first], first⟩,
  ⟨[0, 0, 2, 1, 0, 3, 2, 1, 2, 4, 3, 5, 4, 5], [.rotate 11, .commute first], first⟩,
  ⟨[0, 0, 2, 1, 0, 2, 1, 5, 4, 3, 2, 5, 4, 3],
    [.rotate 8,
     .commute [0, 0, 4, 3, 2, 5, 4, 5, 3, 2, 1, 0, 2, 1],
     .rotate 8,
     .reverse,
     .commute first], first⟩,
  ⟨[0, 0, 2, 1, 0, 2, 1, 4, 3, 2, 5, 4, 3, 5],
    [.rotate 2,
     .commute [2, 1, 0, 2, 1, 0, 0, 4, 3, 2, 5, 4, 5, 3],
     .rotate 13,
     .reverse,
     .commute first], first⟩,
  ⟨[0, 0, 2, 1, 0, 2, 1, 3, 2, 5, 4, 3, 5, 4],
    [.commute [5, 2, 0, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4],
     .reverse,
     .rotate 2,
     .commute [2, 1, 0, 5, 4, 3, 2, 1, 2, 5, 4, 3, 0, 0],
     .rotate 12], first⟩,
  ⟨[0, 0, 2, 1, 0, 2, 1, 3, 2, 4, 3, 5, 4, 5],
    [.commute [2, 0, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5],
     .reverse,
     .rotate 3,
     .commute [2, 1, 0, 5, 4, 3, 2, 1, 2, 5, 4, 3, 0, 0],
     .rotate 12], first⟩,
  ⟨second, [], second⟩,
  ⟨[0, 0, 1, 0, 4, 3, 2, 5, 4, 3, 2, 1, 2, 5], [.rotate 13, .commute second], second⟩,
  ⟨[0, 0, 1, 0, 3, 2, 5, 4, 3, 2, 1, 2, 5, 4], [.rotate 12, .commute second], second⟩,
  ⟨[0, 0, 1, 0, 3, 2, 4, 3, 2, 1, 2, 5, 4, 5], [.rotate 11, .commute second], second⟩,
  ⟨[0, 0, 1, 0, 2, 5, 4, 3, 2, 1, 5, 4, 3, 2],
    [.rotate 11,
     .commute [0, 0, 4, 3, 5, 4, 5, 2, 1, 0, 2, 3, 2, 1],
     .rotate 7,
     .reverse,
     .commute second], second⟩,
  ⟨[0, 0, 1, 0, 2, 4, 3, 2, 1, 5, 4, 3, 2, 5],
    [.rotate 10,
     .commute [0, 0, 4, 3, 5, 4, 5, 2, 1, 0, 2, 3, 2, 1],
     .rotate 7,
     .reverse,
     .commute second], second⟩,
  ⟨[0, 0, 1, 0, 2, 3, 2, 1, 5, 4, 3, 2, 5, 4],
    [.rotate 9,
     .commute [0, 0, 4, 3, 5, 4, 5, 2, 1, 0, 2, 3, 2, 1],
     .rotate 7,
     .reverse,
     .commute second], second⟩,
  ⟨[0, 0, 1, 0, 2, 3, 2, 1, 4, 3, 2, 5, 4, 5],
    [.rotate 2,
     .commute [1, 0, 2, 3, 2, 1, 0, 0, 4, 3, 5, 4, 5, 2],
     .rotate 13,
     .reverse,
     .commute second], second⟩,
  ⟨[0, 0, 1, 0, 2, 5, 4, 3, 2, 1, 2, 5, 4, 3], [.rotate 11, .commute second], second⟩,
  ⟨[0, 0, 1, 0, 2, 4, 3, 2, 1, 2, 5, 4, 3, 5], [.rotate 10, .commute second], second⟩,
  ⟨[0, 0, 1, 0, 2, 3, 2, 1, 2, 5, 4, 3, 5, 4], [.rotate 9, .commute second], second⟩,
  ⟨[0, 0, 1, 0, 2, 3, 2, 1, 2, 4, 3, 5, 4, 5],
    [.rotate 13,
     .commute [0, 0, 1, 0, 2, 3, 2, 1, 2, 5, 4, 3, 5, 4],
     .rotate 9,
     .commute second], second⟩,
  ⟨[0, 0, 1, 0, 5, 4, 3, 2, 1, 2, 5, 4, 3, 2], [.rotate 13, .commute first], first⟩,
  ⟨[0, 0, 1, 0, 4, 3, 2, 1, 2, 5, 4, 3, 2, 5], [.rotate 12, .commute first], first⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 2, 5, 4, 3, 2, 5, 4], [.rotate 11, .commute first], first⟩,
  ⟨[0, 0, 1, 0, 3, 2, 1, 2, 4, 3, 2, 5, 4, 5], [.rotate 10, .commute first], first⟩,
  ⟨[0, 0, 1, 0, 2, 1, 5, 4, 3, 2, 5, 4, 3, 2],
    [.rotate 7,
     .commute [0, 0, 4, 3, 2, 5, 4, 5, 3, 2, 1, 0, 2, 1],
     .rotate 8,
     .reverse,
     .commute first], first⟩,
  ⟨[0, 0, 1, 0, 2, 1, 4, 3, 2, 5, 4, 3, 2, 5],
    [.rotate 2,
     .commute [1, 0, 2, 1, 0, 0, 4, 3, 2, 5, 4, 5, 3, 2],
     .rotate 12,
     .reverse,
     .commute first], first⟩,
  ⟨[0, 0, 1, 0, 2, 1, 3, 2, 5, 4, 3, 2, 5, 4],
    [.commute [5, 0, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 2],
     .reverse,
     .rotate 3,
     .commute [2, 1, 0, 5, 4, 3, 2, 1, 2, 5, 4, 3, 0, 0],
     .rotate 12], first⟩,
  ⟨[0, 0, 1, 0, 2, 1, 3, 2, 4, 3, 2, 5, 4, 5],
    [.commute [0, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 2],
     .reverse,
     .rotate 4,
     .commute [2, 1, 0, 5, 4, 3, 2, 1, 2, 5, 4, 3, 0, 0],
     .rotate 12], first⟩,
  ⟨[0, 0, 1, 0, 2, 1, 2, 5, 4, 3, 2, 5, 4, 3], [.rotate 10, .commute first], first⟩,
  ⟨[0, 0, 1, 0, 2, 1, 2, 4, 3, 2, 5, 4, 3, 5], [.rotate 9, .commute first], first⟩,
  ⟨[0, 0, 1, 0, 2, 1, 2, 3, 2, 5, 4, 3, 5, 4], [.rotate 8, .commute first], first⟩,
  ⟨[0, 0, 1, 0, 2, 1, 2, 3, 2, 4, 3, 5, 4, 5],
    [.rotate 13,
     .commute [0, 0, 1, 0, 2, 1, 2, 3, 2, 5, 4, 3, 5, 4],
     .rotate 8,
     .commute first], first⟩
]

private theorem orders_eq : ordersFor 6 [3,2,3,2,2,2] = routes.map SymmetryRoute.source := by
  rw [ordersFor_eq_reflectedSeeds 6 2 _ (by decide) (by decide)]
  decide +kernel

private theorem routes_checked : routes.all (SymmetryRoute.check 6 representatives) = true := by
  decide +kernel

/-- Reduce every packed signing in the profile to one of the checked symmetry representatives. -/
theorem reduce_to_representatives {r : List Nat} (listed : r ∈ ordersFor 6 [3,2,3,2,2,2])
    {hints : List LoweringHint} {w : BraidWord 6} (eligible : w ∈ signedPackedCandidates 6 r hints)
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    IsUnknot ⟨6,w⟩ ∨ ∃ target ∈ representatives, ∃ v ∈ signedPackedCandidates 6 target [],
      IsKnot ⟨6,v⟩ ∧ jonesCoefficient ⟨6,v⟩ = oneCoefficient ∧ (IsUnknot ⟨6,w⟩ ↔ IsUnknot ⟨6,v⟩) := by
  rw [orders_eq] at listed
  exact reduce_to_symmetry_representatives (.inr rfl) routes_checked listed eligible knot unit

theorem covered_of_representatives (hints : List Nat → List LoweringHint)
    (covered : PackedOrdersCovered 6 representatives (fun _ => [])) :
    PackedOrdersCovered 6 (ordersFor 6 [3,2,3,2,2,2]) hints := by
  rw [orders_eq]
  exact packedOrdersCovered_of_symmetryRoutes (.inr rfl) routes_checked covered

end Jones.FourteenCrossing.Seven323222
