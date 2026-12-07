import Proofs.ThirteenCrossingProfileBatches

/-! Unsigned orders for the six-strand profile `[5,2,2,2,2]`. -/

namespace Jones.ThirteenCrossing.Profile52222

def order0 : List Nat := [0,0,0,1,0,0,4,3,2,1,4,3,2]

def order1 : List Nat := [0,0,0,1,0,0,3,2,1,4,3,2,4]

def order2 : List Nat := [0,0,0,1,0,0,2,1,4,3,2,4,3]

def order3 : List Nat := [0,0,0,1,0,0,2,1,3,2,4,3,4]

def order4 : List Nat := [0,0,0,0,1,0,4,3,2,1,4,3,2]

def order5 : List Nat := [0,0,0,0,1,0,3,2,1,4,3,2,4]

def order6 : List Nat := [0,0,0,0,1,0,2,1,4,3,2,4,3]

def order7 : List Nat := [0,0,0,0,1,0,2,1,3,2,4,3,4]

def orders : List (List Nat) := [order0,order1,order2,order3,order4,order5,order6,order7]

private def seeds : List (List Nat) := [
  [0,0,0,1,0,0,1],
  [0,0,0,0,1,0,1]
]

private theorem seeds_exact : seeds = maximalRunSeeds [5,2,2,2,2] 2 := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem orders_exact : ordersFor 5 [5,2,2,2,2] = orders := by
  rw [ordersFor_eq_maximalRunSeeds 5 2 _ (by decide) (by decide), ← seeds_exact]
  decide +kernel

end Jones.ThirteenCrossing.Profile52222
