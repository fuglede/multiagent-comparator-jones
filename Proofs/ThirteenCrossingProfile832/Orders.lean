import Proofs.ThirteenCrossingProfileBatches

/-! Unsigned orders for the four-strand multiplicity profile `[8,3,2]`. -/

namespace Jones.ThirteenCrossing.Profile832

def profile : List Nat := [8,3,2]

def seeds : List (List Nat) := [
  [0,0,0,0,1,1,0,0,0,0,1],
  [0,0,0,1,0,0,1,0,0,0,1],
  [0,0,0,0,1,0,1,0,0,0,1],
  [0,0,0,0,0,1,1,0,0,0,1],
  [0,0,0,1,0,0,0,1,0,0,1],
  [0,0,0,0,1,0,0,1,0,0,1],
  [0,0,0,0,0,1,0,1,0,0,1],
  [0,0,0,0,0,0,1,1,0,0,1],
  [0,0,0,0,1,0,0,0,1,0,1],
  [0,0,0,0,0,1,0,0,1,0,1],
  [0,0,0,0,0,0,1,0,1,0,1],
  [0,0,0,0,0,0,0,1,1,0,1],
  [0,0,0,0,1,0,0,0,0,1,1],
  [0,0,0,0,0,1,0,0,0,1,1],
  [0,0,0,0,0,0,1,0,0,1,1],
  [0,0,0,0,0,0,0,1,0,1,1]
]

def orders0 : List (List Nat) := [
  [0,0,0,0,1,0,2,1,0,0,0,1,2],
  [0,0,0,0,1,0,1,0,0,0,2,1,2],
  [0,0,0,0,0,1,2,1,0,0,0,1,2],
  [0,0,0,1,0,0,0,1,0,0,2,1,2]
]

def orders1 : List (List Nat) := [
  [0,0,0,0,0,1,0,1,0,0,2,1,2],
  [0,0,0,0,1,0,0,0,2,1,0,1,2],
  [0,0,0,0,1,0,0,0,1,0,2,1,2],
  [0,0,0,0,0,1,0,0,2,1,0,2,1]
]

def orders2 : List (List Nat) := [
  [0,0,0,0,0,1,0,0,2,1,0,1,2],
  [0,0,0,0,0,0,1,0,2,1,0,1,2],
  [0,0,0,0,0,0,1,0,1,0,2,1,2],
  [0,0,0,0,0,0,0,1,2,1,0,1,2]
]

def orders3 : List (List Nat) := [
  [0,0,0,0,0,1,0,0,0,2,1,2,1],
  [0,0,0,0,0,1,0,0,0,1,2,1,2],
  [0,0,0,0,0,0,0,1,0,2,1,2,1],
  [0,0,0,0,0,0,0,1,0,1,2,1,2]
]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem complete : seeds = maximalRunSeeds profile 2 := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem exactOrders : ordersFromSeeds 3 2 profile seeds = orders0 ++ orders1 ++ orders2 ++ orders3 := by
  decide +kernel

end Jones.ThirteenCrossing.Profile832
