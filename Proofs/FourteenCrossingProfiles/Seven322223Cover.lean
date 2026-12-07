import Proofs.FourteenCrossingProfiles.Seven322223ThirdCover
import Proofs.FourteenCrossingSymmetryCover

/-! Rotations and reflection carry all three representatives to the certified order. -/

namespace Jones.FourteenCrossing.Seven322223

open AdjacentProjection ThirteenCrossing

private def rotate (w : List Nat) (cut : Nat) : List Nat := w.drop cut ++ w.take cut

private def firstToSecond : List SymmetryMove :=
  let intermediate := normalOrder 6 (rotate second 9)
  [.reflect, .commute (rotate intermediate 2), .rotate 12, .commute (rotate second 9), .rotate 5]

private def secondToThird : List SymmetryMove :=
  let intermediate := normalOrder 6 (rotate second 10)
  [.rotate 10, .commute intermediate, .rotate 2, .commute (third.map (5 - ·)), .reflect]

private def routes : List SymmetryRoute :=
  [⟨first,firstToSecond ++ secondToThird,third⟩, ⟨second,secondToThird,third⟩, ⟨third,[],third⟩]

private theorem routes_eq : routes.map SymmetryRoute.source = representatives := rfl

private theorem routes_checked : routes.all (SymmetryRoute.check 6 [third]) = true := by
  decide +kernel

private theorem covered_representatives : PackedOrdersCovered 6 representatives (fun _ => []) := by
  rw [← routes_eq]
  apply packedOrdersCovered_of_symmetryRoutes (.inr rfl) routes_checked
  intro r listed w eligible knot unit
  obtain rfl := List.mem_singleton.mp listed
  exact Third.detects eligible knot unit

/-- Every packed signing in the seven-strand 3, 2, 2, 2, 2, 3 profile is detected. -/
theorem covered (hints : List Nat → List LoweringHint) :
    PackedOrdersCovered 6 (ordersFor 6 [3,2,2,2,2,3]) hints := by
  intro r listed w eligible knot unit
  rcases reduce_to_representatives listed eligible knot unit with done |
    ⟨target,member,v,signed,vKnot,vUnit,move⟩
  · exact done
  · exact move.trans (covered_representatives target member v signed vKnot vUnit)

end Jones.FourteenCrossing.Seven322223
