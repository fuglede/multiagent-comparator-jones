import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven224222

open ThirteenCrossing

def seeds5 : List (List Nat) := [
  [0, 1, 0, 2, 2, 2, 1, 2]
]

def orders5 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCheck5 : ordersFromReflectedSeeds 6 3 [2,2,4,2,2,2] seeds5 = orders5 := by
  decide +kernel

end Jones.FourteenCrossing.Seven224222
