import Proofs.FourteenCrossingProfileBatches

/-! Five-strand order batches for the 5, 2, 2, 5 profile. -/

namespace Jones.FourteenCrossing.Five5225

open AdjacentProjection ThirteenCrossing

private def orders : List (List Nat) := [
  [0, 0, 0, 1, 0, 0, 3, 3, 2, 1, 3, 3, 3, 2],
  [0, 0, 0, 1, 0, 0, 3, 3, 2, 1, 3, 3, 2, 3],
  [0, 0, 0, 1, 0, 0, 3, 2, 1, 3, 3, 3, 2, 3],
  [0, 0, 0, 1, 0, 0, 3, 2, 1, 3, 3, 2, 3, 3],
  [0, 0, 0, 1, 0, 0, 2, 1, 3, 3, 3, 2, 3, 3],
  [0, 0, 0, 1, 0, 0, 2, 1, 3, 3, 2, 3, 3, 3],
  [0, 0, 0, 0, 1, 0, 3, 3, 3, 2, 1, 3, 3, 2],
  [0, 0, 0, 0, 1, 0, 3, 3, 2, 1, 3, 3, 3, 2],
  [0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 3, 3, 3, 2],
  [0, 0, 0, 0, 1, 0, 3, 3, 3, 2, 1, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 3, 3, 2, 1, 3, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 3, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 2, 1, 3, 3, 3, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 3, 3, 2, 1, 3, 2, 3, 3],
  [0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 3, 2, 3, 3],
  [0, 0, 0, 0, 1, 0, 2, 1, 3, 3, 3, 2, 3, 3],
  [0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 2, 3, 3, 3],
  [0, 0, 0, 0, 1, 0, 2, 1, 3, 3, 2, 3, 3, 3],
  [0, 0, 0, 0, 1, 0, 2, 1, 3, 2, 3, 3, 3, 3]
]

private def hintTable : List (List Nat × List LoweringHint) := [
  ([0, 0, 0, 1, 0, 0, 3, 3, 2, 1, 3, 3, 3, 2], [⟨7,0,0,1,7⟩, ⟨12,0,0,6,3⟩]),
  ([0, 0, 0, 1, 0, 0, 3, 3, 2, 1, 3, 3, 2, 3], [⟨7,0,0,1,7⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 1, 0, 0, 3, 2, 1, 3, 3, 3, 2, 3], [⟨4,2,2,3,10⟩, ⟨5,1,1,2,9⟩, ⟨6,0,0,1,8⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 1, 0, 0, 3, 2, 1, 3, 3, 2, 3, 3], [⟨4,2,2,3,10⟩, ⟨5,1,1,2,9⟩, ⟨6,0,0,1,8⟩, ⟨10,0,0,0,4⟩]),
  ([0, 0, 0, 1, 0, 0, 2, 1, 3, 3, 3, 2, 3, 3], [⟨10,0,0,0,4⟩]),
  ([0, 0, 0, 1, 0, 0, 2, 1, 3, 3, 2, 3, 3, 3], [⟨9,0,0,0,5⟩]),
  ([0, 0, 0, 0, 1, 0, 3, 3, 3, 2, 1, 3, 3, 2], [⟨8,0,0,1,6⟩, ⟨12,0,0,6,3⟩]),
  ([0, 0, 0, 0, 1, 0, 3, 3, 2, 1, 3, 3, 3, 2], [⟨7,0,0,1,7⟩, ⟨12,0,0,6,3⟩]),
  ([0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 3, 3, 3, 2], [⟨5,1,1,2,9⟩, ⟨6,0,0,1,8⟩, ⟨12,0,0,6,3⟩]),
  ([0, 0, 0, 0, 1, 0, 3, 3, 3, 2, 1, 3, 2, 3], [⟨8,0,0,1,6⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 0, 1, 0, 3, 3, 2, 1, 3, 3, 2, 3], [⟨7,0,0,1,7⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 3, 3, 2, 3], [⟨5,1,1,2,9⟩, ⟨6,0,0,1,8⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 0, 1, 0, 2, 1, 3, 3, 3, 3, 2, 3], [⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 0, 1, 0, 3, 3, 2, 1, 3, 2, 3, 3], [⟨7,0,0,1,7⟩, ⟨10,0,0,0,4⟩]),
  ([0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 3, 2, 3, 3], [⟨5,1,1,2,9⟩, ⟨6,0,0,1,8⟩, ⟨10,0,0,0,4⟩]),
  ([0, 0, 0, 0, 1, 0, 2, 1, 3, 3, 3, 2, 3, 3], [⟨10,0,0,0,4⟩]),
  ([0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 2, 3, 3, 3], [⟨5,1,1,2,9⟩, ⟨6,0,0,1,8⟩, ⟨9,0,0,0,5⟩]),
  ([0, 0, 0, 0, 1, 0, 2, 1, 3, 3, 2, 3, 3, 3], [⟨9,0,0,0,5⟩]),
  ([0, 0, 0, 0, 1, 0, 2, 1, 3, 2, 3, 3, 3, 3], [⟨8,0,0,0,6⟩])
]

def hints := checkedFiveHints hintTable

theorem hints_checked (r : List Nat) :
    (hints r).all (checkLoweringHint (decodeIndices 4 r)) = true := checkedFiveHints_checked _ r

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

private def paths : ShorteningTable 4 := [
  ([p 0, p 0, p 0, p 0, p 1, p 0, m 2, p 1, m 3, m 3, m 3, m 3, p 2, m 3],
   [.fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, m 2, p 1, m 3, m 3, m 3, m 3, p 2, m 3],
   [.fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, m 2, m 1, m 3, m 3, m 3, m 3, p 2, m 3],
   [.flype 0 4 5 true, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 1 1 1], .fixed 4 [.cycle 2, .braid 1 4 5], .fixed 4 [.cycle 6, .braid 0 0 4], .fixed 4 [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 0, p 0, p 1, p 0, m 2, p 1, m 3, p 2, m 3, m 3, m 3, m 3],
   [.fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 9, .braid 4 4 4], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, m 2, p 1, m 3, p 2, m 3, m 3, m 3, m 3],
   [.fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 9, .braid 4 4 4], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, m 2, m 1, m 3, p 2, m 3, m 3, m 3, m 3],
   [.flype 0 4 5 true, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 3, .exposeCycle 3], .fixed 4 [.cycle 0, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 4], .fixed 4 [.cycle 9, .braid 0 0 3], .fixed 4 [.cycle 11, .cancel 0 2]])
]

set_option maxHeartbeats 6000000 in
theorem checkedPaths : checkReplayTableFor shorteningTarget paths = true := by decide +kernel

def rejects := checkFivePackedOrder hints paths

def batchOrders (offset : Nat) : List (List Nat) := (orders.drop offset).take 12

def offsets : List Nat := [0,12]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem orders_eq : ordersFromReflectedSeeds 4 2 [5,2,2,5] (maximalRunSeeds [5,2,2,5] 2) = orders := by
  decide +kernel

private theorem batches_eq : offsets.flatMap batchOrders = orders := by decide +kernel

theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [5,2,2,5]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [ordersFor_eq_reflectedSeeds 4 2 [5,2,2,5] (by decide) (by decide), orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

end Jones.FourteenCrossing.Five5225
