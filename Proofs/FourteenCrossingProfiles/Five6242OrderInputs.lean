import Proofs.FourteenCrossingProfileBatches
import Proofs.ThirteenCrossingHintedProfiles.Table

/-! A five-strand fourteen-crossing profile with multiplicities 6, 2, 4, 2. -/

namespace Jones.FourteenCrossing.Five6242

open AdjacentProjection ThirteenCrossing

private def entries : List (List Nat × List LoweringHint) := [
  ([0, 0, 0, 0, 0, 2, 3, 2, 1, 0, 2, 1, 2, 3], [⟨7,0,0,1,7⟩]),
  ([0, 0, 0, 0, 0, 2, 2, 1, 0, 2, 1, 3, 2, 3], [⟨6,0,0,1,8⟩]),
  ([0, 0, 0, 0, 0, 1, 0, 3, 2, 3, 2, 2, 1, 2], [⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 0, 0, 1, 0, 2, 3, 2, 3, 2, 1, 2], [⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 0, 0, 1, 0, 2, 3, 2, 2, 1, 2, 3], [⟨10,0,0,0,4⟩]),
  ([0, 0, 0, 0, 0, 2, 1, 0, 2, 1, 3, 2, 3, 2], [⟨5,0,0,1,9⟩]),
  ([0, 0, 0, 0, 0, 2, 1, 0, 3, 2, 1, 2, 2, 3], [⟨9,0,0,0,5⟩]),
  ([0, 0, 0, 0, 0, 2, 1, 0, 2, 1, 2, 3, 2, 3], [⟨5,0,0,1,8⟩]),
  ([0, 0, 0, 0, 0, 1, 0, 3, 2, 1, 2, 2, 3, 2], [⟨8,0,0,0,6⟩]),
  ([0, 0, 0, 0, 0, 1, 0, 2, 1, 2, 3, 2, 3, 2], [⟨7,0,0,0,7⟩]),
  ([0, 0, 0, 0, 0, 1, 0, 2, 1, 2, 2, 3, 2, 3], [⟨7,0,0,0,6⟩])
]

def hints (r : List Nat) : List LoweringHint := (entries.lookup r).getD (loweringHints (decodeIndices 4 r))

theorem hints_checked (r : List Nat) :
    (hints r).all (checkLoweringHint (decodeIndices 4 r)) = true := by
  apply ThirteenCrossing.HintedProfiles.lookupHints_checked 4 entries
  decide +kernel

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths : ShorteningTable 4 := [
  ([p 0,p 0,p 0,p 0,p 0,m 1,m 0,m 2,m 2,p 3,m 2,m 1,p 3,m 2],
   [.fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0]]),
  ([p 0,p 0,p 0,p 0,p 0,m 1,m 0,m 2,m 1,p 3,m 2,p 3,m 2,m 2],
   [.fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .flype 2 2 12 false, .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]])
]

theorem checkedPaths : checkReplayTableFor shorteningTarget paths = true := by decide +kernel


private def orders : List (List Nat) := [
  [0, 0, 0, 1, 0, 0, 0, 2, 3, 2, 2, 1, 2, 3],
  [0, 0, 0, 1, 0, 0, 0, 2, 2, 2, 1, 3, 2, 3],
  [0, 0, 0, 1, 0, 0, 0, 2, 2, 1, 3, 2, 3, 2],
  [0, 0, 0, 1, 0, 0, 0, 2, 3, 2, 1, 2, 2, 3],
  [0, 0, 0, 1, 0, 0, 0, 2, 2, 1, 2, 3, 2, 3],
  [0, 0, 0, 1, 0, 0, 0, 2, 1, 3, 2, 3, 2, 2],
  [0, 0, 0, 1, 0, 0, 0, 2, 1, 2, 3, 2, 3, 2],
  [0, 0, 0, 1, 0, 0, 0, 2, 1, 3, 2, 2, 2, 3],
  [0, 0, 0, 1, 0, 0, 0, 2, 1, 2, 2, 3, 2, 3],
  [0, 0, 0, 0, 0, 2, 3, 2, 1, 0, 2, 1, 2, 3],
  [0, 0, 0, 0, 0, 2, 2, 1, 0, 2, 1, 3, 2, 3],
  [0, 0, 0, 0, 0, 2, 1, 0, 2, 3, 2, 1, 3, 2],
  [0, 0, 0, 0, 0, 2, 1, 0, 3, 2, 2, 1, 2, 3],
  [0, 0, 0, 0, 0, 2, 1, 0, 2, 2, 1, 3, 2, 3],
  [0, 0, 0, 0, 0, 1, 0, 3, 2, 3, 2, 2, 1, 2],
  [0, 0, 0, 0, 0, 1, 0, 2, 3, 2, 3, 2, 1, 2],
  [0, 0, 0, 0, 0, 1, 0, 3, 2, 2, 2, 1, 3, 2],
  [0, 0, 0, 0, 0, 1, 0, 2, 2, 3, 2, 1, 3, 2],
  [0, 0, 0, 0, 0, 1, 0, 2, 3, 2, 2, 1, 2, 3],
  [0, 0, 0, 0, 0, 1, 0, 2, 2, 2, 1, 3, 2, 3],
  [0, 0, 0, 0, 0, 2, 1, 0, 3, 2, 1, 3, 2, 2],
  [0, 0, 0, 0, 0, 2, 1, 0, 2, 1, 3, 2, 3, 2],
  [0, 0, 0, 0, 0, 2, 1, 0, 3, 2, 1, 2, 2, 3],
  [0, 0, 0, 0, 0, 2, 1, 0, 2, 1, 2, 3, 2, 3],
  [0, 0, 0, 0, 0, 1, 0, 3, 2, 3, 2, 1, 2, 2],
  [0, 0, 0, 0, 0, 1, 0, 2, 3, 2, 1, 3, 2, 2],
  [0, 0, 0, 0, 0, 1, 0, 3, 2, 2, 1, 2, 3, 2],
  [0, 0, 0, 0, 0, 1, 0, 2, 2, 1, 3, 2, 3, 2],
  [0, 0, 0, 0, 0, 1, 0, 2, 3, 2, 1, 2, 2, 3],
  [0, 0, 0, 0, 0, 1, 0, 2, 2, 1, 2, 3, 2, 3],
  [0, 0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 2, 2, 2],
  [0, 0, 0, 0, 0, 1, 0, 2, 1, 3, 2, 3, 2, 2],
  [0, 0, 0, 0, 0, 1, 0, 3, 2, 1, 2, 2, 3, 2],
  [0, 0, 0, 0, 0, 1, 0, 2, 1, 2, 3, 2, 3, 2],
  [0, 0, 0, 0, 0, 1, 0, 2, 1, 3, 2, 2, 2, 3],
  [0, 0, 0, 0, 0, 1, 0, 2, 1, 2, 2, 3, 2, 3]
]

def batchOrders (offset : Nat) : List (List Nat) := (orders.drop offset).take 6

def offsets : List Nat := [0,6,12,18,24,30]

def rejects := checkFivePackedOrder hints paths

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem orders_eq : ordersFromSeeds 4 2 [6,2,4,2] (maximalRunSeeds [6,2,4,2] 2) = orders := by
  decide +kernel

private theorem batches_eq : offsets.flatMap batchOrders = orders := by decide +kernel

theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [6,2,4,2]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [ordersFor_eq_maximalRunSeeds 4 2 [6,2,4,2] (by decide) (by decide), orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

end Jones.FourteenCrossing.Five6242
