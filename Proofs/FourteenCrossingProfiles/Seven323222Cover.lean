import Proofs.FourteenCrossingProfiles.Seven323222FirstCover
import Proofs.FourteenCrossingProfiles.Seven323222SecondCover

/-! Complete detection for the seven-strand 3, 2, 3, 2, 2, 2 profile. -/

namespace Jones.FourteenCrossing.Seven323222

open AdjacentProjection ThirteenCrossing

theorem covered (hints : List Nat → List LoweringHint) :
    PackedOrdersCovered 6 (ordersFor 6 [3,2,3,2,2,2]) hints := by
  apply covered_of_representatives hints
  intro r listed w eligible knot unit
  have choice : r = first ∨ r = second := by simpa [representatives] using listed
  rcases choice with rfl | rfl
  · exact First.detects eligible knot unit
  · exact Second.detects eligible knot unit

end Jones.FourteenCrossing.Seven323222
