import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven232232

open ThirteenCrossing

def seeds8 : List (List Nat) := [
  [0, 1, 0, 2, 1, 1, 2]
]

def orders8 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCheck8 : ordersFromReflectedSeeds 6 3 [2,3,2,2,3,2] seeds8 = orders8 := by
  decide +kernel

end Jones.FourteenCrossing.Seven232232
