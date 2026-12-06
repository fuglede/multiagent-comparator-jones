import Proofs.FourteenCrossingProfileBatches

/-! Five-strand order batches for the 2, 6, 3, 3 profile. -/

namespace Jones.FourteenCrossing.Five2633

open AdjacentProjection ThirteenCrossing

def orders : List (List Nat) := [
  [0, 1, 0, 1, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1],
  [0, 1, 0, 1, 1, 2, 1, 3, 2, 1, 3, 2, 1, 3],
  [0, 1, 0, 1, 3, 2, 1, 3, 2, 1, 1, 1, 3, 2],
  [0, 1, 0, 1, 2, 1, 3, 2, 1, 1, 1, 3, 2, 3],
  [0, 1, 0, 1, 3, 2, 1, 1, 1, 3, 2, 1, 3, 2],
  [0, 1, 0, 1, 2, 1, 1, 1, 3, 2, 1, 3, 2, 3],
  [0, 1, 0, 1, 1, 1, 3, 2, 1, 3, 2, 1, 3, 2],
  [0, 1, 0, 1, 1, 1, 2, 1, 3, 2, 1, 3, 2, 3]
]

private def hintTable : List (List Nat × List LoweringHint) := [
  ([0, 1, 0, 1, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1], [⟨1,0,0,0,13⟩, ⟨5,0,0,1,9⟩, ⟨8,0,0,1,6⟩, ⟨11,0,0,6,4⟩, ⟨13,0,0,0,0⟩]),
  ([0, 1, 0, 1, 1, 2, 1, 3, 2, 1, 3, 2, 1, 3], [⟨1,0,0,0,12⟩, ⟨7,0,0,1,7⟩, ⟨10,0,0,1,4⟩, ⟨12,0,1,1,0⟩]),
  ([0, 1, 0, 1, 3, 2, 1, 3, 2, 1, 1, 1, 3, 2], [⟨1,0,0,0,11⟩, ⟨4,0,0,1,10⟩, ⟨7,0,0,3,7⟩, ⟨12,0,0,4,3⟩]),
  ([0, 1, 0, 1, 2, 1, 3, 2, 1, 1, 1, 3, 2, 3], [⟨1,0,0,0,10⟩, ⟨6,0,0,3,8⟩, ⟨11,0,0,0,3⟩]),
  ([0, 1, 0, 1, 3, 2, 1, 1, 1, 3, 2, 1, 3, 2], [⟨1,0,0,0,11⟩, ⟨4,0,0,3,10⟩, ⟨9,0,0,1,5⟩, ⟨12,0,0,4,3⟩]),
  ([0, 1, 0, 1, 2, 1, 1, 1, 3, 2, 1, 3, 2, 3], [⟨1,0,0,0,10⟩, ⟨8,0,0,1,6⟩, ⟨11,0,0,0,3⟩]),
  ([0, 1, 0, 1, 1, 1, 3, 2, 1, 3, 2, 1, 3, 2], [⟨1,0,0,0,11⟩, ⟨6,0,0,1,8⟩, ⟨9,0,0,1,5⟩, ⟨12,0,0,6,3⟩]),
  ([0, 1, 0, 1, 1, 1, 2, 1, 3, 2, 1, 3, 2, 3], [⟨1,0,0,0,10⟩, ⟨8,0,0,1,6⟩, ⟨11,0,0,0,3⟩])
]

def hints := checkedFiveHints hintTable

theorem hints_checked (r : List Nat) :
    (hints r).all (checkLoweringHint (decodeIndices 4 r)) = true := checkedFiveHints_checked _ r

private def paths : ShorteningTable 4 := []

set_option maxHeartbeats 6000000 in
theorem checkedPaths : checkReplayTableFor shorteningTarget paths = true := by decide +kernel

def rejects := checkFivePackedOrder hints paths

def batchOrders (offset : Nat) : List (List Nat) := (orders.drop offset).take (if offset = 0 then 4 else if offset = 4 then 4 else 8)

def offsets : List Nat := [0, 4]

theorem batches_eq : offsets.flatMap batchOrders = orders := by decide +kernel

end Jones.FourteenCrossing.Five2633
