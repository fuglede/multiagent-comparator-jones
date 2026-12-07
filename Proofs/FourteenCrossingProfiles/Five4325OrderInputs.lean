import Proofs.FourteenCrossingProfileBatches

/-! Five-strand order batches for the 4, 3, 2, 5 profile. -/

namespace Jones.FourteenCrossing.Five4325

open AdjacentProjection ThirteenCrossing

private def orders : List (List Nat) := [
  [0, 0, 0, 1, 3, 3, 2, 1, 0, 1, 3, 3, 2, 3],
  [0, 0, 0, 1, 3, 2, 1, 0, 1, 3, 3, 2, 3, 3],
  [0, 0, 0, 1, 0, 3, 3, 2, 1, 3, 3, 2, 1, 3],
  [0, 0, 0, 1, 0, 3, 2, 1, 3, 3, 2, 1, 3, 3],
  [0, 0, 0, 1, 0, 2, 1, 3, 3, 2, 1, 3, 3, 3],
  [0, 0, 0, 1, 0, 1, 3, 3, 2, 1, 3, 3, 2, 3],
  [0, 0, 0, 1, 0, 1, 3, 2, 1, 3, 3, 2, 3, 3]
]

private def hintTable : List (List Nat × List LoweringHint) := [
  ([0, 0, 0, 1, 3, 3, 2, 1, 0, 1, 3, 3, 2, 3], [⟨5,0,0,3,9⟩, ⟨7,0,0,0,2⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 1, 3, 2, 1, 0, 1, 3, 3, 2, 3, 3], [⟨4,0,0,3,10⟩, ⟨6,0,0,0,2⟩, ⟨10,0,0,0,4⟩]),
  ([0, 0, 0, 1, 0, 3, 3, 2, 1, 3, 3, 2, 1, 3], [⟨6,0,0,1,8⟩, ⟨10,0,0,1,4⟩]),
  ([0, 0, 0, 1, 0, 3, 2, 1, 3, 3, 2, 1, 3, 3], [⟨4,1,1,2,10⟩, ⟨5,0,0,1,9⟩, ⟨9,0,0,1,5⟩]),
  ([0, 0, 0, 1, 0, 2, 1, 3, 3, 2, 1, 3, 3, 3], [⟨8,0,0,1,6⟩]),
  ([0, 0, 0, 1, 0, 1, 3, 3, 2, 1, 3, 3, 2, 3], [⟨3,0,0,0,7⟩, ⟨7,0,0,1,7⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 1, 0, 1, 3, 2, 1, 3, 3, 2, 3, 3], [⟨3,0,0,0,6⟩, ⟨6,0,0,1,8⟩, ⟨10,0,0,0,4⟩])
]

def hints := checkedFiveHints hintTable

theorem hints_checked (r : List Nat) :
    (hints r).all (checkLoweringHint (decodeIndices 4 r)) = true := checkedFiveHints_checked _ r

private def paths : ShorteningTable 4 := []

set_option maxHeartbeats 6000000 in
theorem checkedPaths : checkReplayTableFor shorteningTarget paths = true := by decide +kernel

def rejects := checkFivePackedOrder hints paths

def batchOrders (offset : Nat) : List (List Nat) := (orders.drop offset).take 12

def offsets : List Nat := [0]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem orders_eq : ordersFromReflectedSeeds 4 2 [4,3,2,5] (maximalRunSeeds [4,3,2,5] 2) = orders := by
  decide +kernel

private theorem batches_eq : offsets.flatMap batchOrders = orders := by decide +kernel

theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [4,3,2,5]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [ordersFor_eq_reflectedSeeds 4 2 [4,3,2,5] (by decide) (by decide), orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

end Jones.FourteenCrossing.Five4325
