import Proofs.ThirteenCrossingOrderCover

namespace Jones.FourteenCrossing.Seven232322

open ThirteenCrossing

def seeds2 : List (List Nat) := [
  [0, 1, 2, 1, 0, 2, 1]
]

def orders2 : List (List Nat) := []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCheck2 : ordersFromReflectedSeeds 6 3 [2,3,2,3,2,2] seeds2 = orders2 := by
  decide +kernel

end Jones.FourteenCrossing.Seven232322
