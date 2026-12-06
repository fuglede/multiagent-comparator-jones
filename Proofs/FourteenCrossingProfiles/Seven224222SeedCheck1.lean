import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven224222

open ThirteenCrossing

def seeds1 : List (List Nat) := [
  [0, 2, 2, 1, 0, 2, 2, 1]
]

def orders1 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCheck1 : ordersFromReflectedSeeds 6 3 [2,2,4,2,2,2] seeds1 = orders1 := by
  decide +kernel

end Jones.FourteenCrossing.Seven224222
