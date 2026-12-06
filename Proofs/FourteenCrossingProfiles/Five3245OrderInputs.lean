import Proofs.FourteenCrossingProfileBatches

/-! Five-strand order batches for the 3, 2, 4, 5 profile. -/

namespace Jones.FourteenCrossing.Five3245

open AdjacentProjection ThirteenCrossing

def orders : List (List Nat) := [
  [0, 0, 1, 0, 2, 3, 3, 2, 2, 1, 3, 3, 2, 3],
  [0, 0, 1, 0, 3, 2, 3, 2, 1, 3, 2, 3, 2, 3],
  [0, 0, 1, 0, 3, 2, 1, 3, 3, 2, 2, 3, 3, 2],
  [0, 0, 1, 0, 3, 2, 1, 3, 3, 2, 2, 3, 2, 3],
  [0, 0, 1, 0, 2, 1, 3, 3, 2, 2, 3, 3, 2, 3]
]

private def hintTable : List (List Nat × List LoweringHint) := [
  ([0, 0, 1, 0, 2, 3, 3, 2, 2, 1, 3, 3, 2, 3], [⟨11,0,0,0,3⟩]),
  ([0, 0, 1, 0, 3, 2, 3, 2, 1, 3, 2, 3, 2, 3], [⟨3,1,1,1,11⟩, ⟨4,0,0,0,10⟩, ⟨6,0,0,1,8⟩, ⟨9,0,0,0,5⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 1, 0, 3, 2, 1, 3, 3, 2, 2, 3, 3, 2], [⟨3,1,1,2,11⟩, ⟨4,0,0,1,10⟩, ⟨12,0,0,4,3⟩]),
  ([0, 0, 1, 0, 3, 2, 1, 3, 3, 2, 2, 3, 2, 3], [⟨3,1,1,2,11⟩, ⟨4,0,0,1,10⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 1, 0, 2, 1, 3, 3, 2, 2, 3, 3, 2, 3], [⟨11,0,0,0,3⟩])
]

def hints := checkedFiveHints hintTable

theorem hints_checked (r : List Nat) :
    (hints r).all (checkLoweringHint (decodeIndices 4 r)) = true := checkedFiveHints_checked _ r

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

private def paths : ShorteningTable 4 := [
  ([p 0, p 0, p 1, m 0, m 2, m 3, m 3, p 2, p 2, p 1, m 3, m 3, p 2, m 3],
   [.fixed 4 [.cycle 10, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 1 1 1], .fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, m 3, p 2, p 1, m 3, m 3, p 2, p 2, p 3, m 2, p 3],
   [.fixed 4 [.cycle 13, .cancel 0 4]]),
  ([p 0, p 0, p 1, m 0, m 3, p 2, m 1, m 3, m 3, p 2, p 2, p 3, m 2, p 3],
   [.fixed 4 [.cycle 13, .cancel 0 4]]),
  ([p 0, p 0, p 1, m 0, m 3, p 2, p 1, m 3, m 3, m 2, m 2, p 3, m 2, p 3],
   [.fixed 4 [.cycle 13, .cancel 0 4]]),
  ([p 0, p 0, m 1, p 0, p 3, m 2, m 1, p 3, p 3, m 2, m 2, m 3, p 2, m 3],
   [.fixed 4 [.cycle 13, .cancel 0 4]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 3, m 3, m 2, m 2, p 3, p 3, m 2, p 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, m 3, m 3, m 2, m 2, p 3, p 3, m 2, p 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 3, p 3, p 2, p 2, m 3, m 3, p 2, m 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 3, p 2, p 2, m 3, m 3, p 2, m 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true])
]

set_option maxHeartbeats 6000000 in
theorem checkedPaths : checkReplayTableFor shorteningTarget paths = true := by decide +kernel

def rejects := checkFivePackedOrder hints paths

def batchOrders (offset : Nat) : List (List Nat) := (orders.drop offset).take 12

def offsets : List Nat := [0]

theorem batches_eq : offsets.flatMap batchOrders = orders := by decide +kernel

end Jones.FourteenCrossing.Five3245
