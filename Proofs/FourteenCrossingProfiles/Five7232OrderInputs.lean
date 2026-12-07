import Proofs.FourteenCrossingProfileBatches

/-! Partition the five-strand 7, 2, 3, 2 profile into order batches. -/

namespace Jones.FourteenCrossing.Five7232

open AdjacentProjection BoundaryMatchingTransfer ThirteenCrossing

private def orders : List (List Nat) := [
  [0, 0, 0, 0, 2, 1, 0, 0, 0, 3, 2, 1, 2, 3],
  [0, 0, 0, 0, 2, 1, 0, 0, 0, 2, 1, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 0, 0, 3, 2, 3, 2, 1, 2],
  [0, 0, 0, 0, 1, 0, 0, 0, 2, 3, 2, 1, 3, 2],
  [0, 0, 0, 0, 1, 0, 0, 0, 2, 3, 2, 1, 2, 3],
  [0, 0, 0, 0, 1, 0, 0, 0, 3, 2, 1, 2, 3, 2],
  [0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 3, 2, 3, 2],
  [0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 2, 3, 2, 3],
  [0, 0, 0, 0, 0, 2, 1, 0, 0, 3, 2, 1, 2, 3],
  [0, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 3, 2, 3],
  [0, 0, 0, 0, 0, 1, 0, 0, 3, 2, 3, 2, 1, 2],
  [0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 2, 1, 3, 2],
  [0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 2, 1, 2, 3],
  [0, 0, 0, 0, 0, 1, 0, 0, 3, 2, 1, 2, 3, 2],
  [0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 3, 2, 3, 2],
  [0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 2, 3, 2, 3],
  [0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 2, 1, 2, 3],
  [0, 0, 0, 0, 0, 0, 2, 1, 0, 2, 1, 3, 2, 3],
  [0, 0, 0, 0, 0, 0, 1, 0, 3, 2, 3, 2, 1, 2],
  [0, 0, 0, 0, 0, 0, 1, 0, 2, 3, 2, 1, 3, 2],
  [0, 0, 0, 0, 0, 0, 1, 0, 2, 3, 2, 1, 2, 3],
  [0, 0, 0, 0, 0, 0, 1, 0, 3, 2, 1, 2, 3, 2],
  [0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 3, 2, 3, 2],
  [0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 2, 3, 2, 3]
]

def offsets : List Nat := [0,6,12,18]

def batchOrders (offset : Nat) : List (List Nat) := (orders.drop offset).take 6

def rejects (r : List Nat) : Bool :=
  packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 r) (signedCandidatesWithSlots 4 r [])

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem orders_eq : ordersFromSeeds 4 2 [7,2,3,2] (maximalRunSeeds [7,2,3,2] 2) = orders := by
  decide +kernel

private theorem batches_eq : offsets.flatMap batchOrders = orders := by decide +kernel

theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [7,2,3,2]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [ordersFor_eq_maximalRunSeeds 4 2 [7,2,3,2] (by decide) (by decide), orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

end Jones.FourteenCrossing.Five7232
