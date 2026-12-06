import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven224222

open ThirteenCrossing

def seeds7 : List (List Nat) := [
  [0, 1, 0, 2, 2, 1, 2, 2]
]

def orders7 : List (List Nat) := [
  [0, 1, 0, 2, 2, 1, 3, 2, 4, 3, 2, 5, 4, 5]
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCheck7 : ordersFromReflectedSeeds 6 3 [2,2,4,2,2,2] seeds7 = orders7 := by
  decide +kernel

end Jones.FourteenCrossing.Seven224222
