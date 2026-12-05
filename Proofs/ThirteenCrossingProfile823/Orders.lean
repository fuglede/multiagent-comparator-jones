import Proofs.ThirteenCrossingProfileBatches

/-! Unsigned orders for the four-strand multiplicity profile `[8,2,3]`. -/

namespace Jones.ThirteenCrossing.Profile823

def profile : List Nat := [8,2,3]

def seeds : List (List Nat) := [
  [0,0,0,0,1,0,0,0,0,1],
  [0,0,0,0,0,1,0,0,0,1],
  [0,0,0,0,0,0,1,0,0,1],
  [0,0,0,0,0,0,0,1,0,1]
]

def firstOrders : List (List Nat) := [
  [0,0,0,0,0,2,1,0,0,0,2,1,2],
  [0,0,0,0,0,1,0,0,0,2,2,1,2],
  [0,0,0,0,0,1,0,0,0,2,1,2,2]
]

def lastOrders : List (List Nat) := [
  [0,0,0,0,0,0,0,2,1,0,2,1,2],
  [0,0,0,0,0,0,0,1,0,2,2,1,2],
  [0,0,0,0,0,0,0,1,0,2,1,2,2]
]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem complete : seeds = maximalRunSeeds profile 2 := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem exactOrders : ordersFromSeeds 3 2 profile seeds = firstOrders ++ lastOrders := by decide +kernel

end Jones.ThirteenCrossing.Profile823
