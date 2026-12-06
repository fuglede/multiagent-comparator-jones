import Proofs.FourteenCrossingProfileBatches
import Proofs.ThirteenCrossingHintedProfiles.Table

/-! A five-strand fourteen-crossing profile with multiplicities 7, 3, 2, 2. -/

namespace Jones.FourteenCrossing.Five7322

open AdjacentProjection ThirteenCrossing

private def entries : List (List Nat × List LoweringHint) := [
  ([0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 2, 1, 3, 2], [⟨4,0,0,0,8⟩]),
  ([0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 1, 3, 2, 3], [⟨4,0,0,0,7⟩]),
  ([0, 0, 0, 0, 1, 0, 0, 3, 2, 1, 0, 1, 3, 2], [⟨9,0,0,0,2⟩]),
  ([0, 0, 0, 0, 1, 0, 0, 2, 1, 0, 1, 3, 2, 3], [⟨8,0,0,0,2⟩])
]

def hints (r : List Nat) : List LoweringHint := (entries.lookup r).getD (loweringHints (decodeIndices 4 r))

theorem hints_checked (r : List Nat) :
    (hints r).all (checkLoweringHint (decodeIndices 4 r)) = true := by
  apply ThirteenCrossing.HintedProfiles.lookupHints_checked 4 entries
  decide +kernel

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths : ShorteningTable 4 := [
  ([p 0,p 0,p 0,m 1,m 0,m 0,m 3,p 2,m 1,m 0,m 0,p 1,m 3,p 2],
   [.fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0,p 0,p 0,m 1,m 0,m 0,p 2,m 1,m 0,m 0,p 1,m 3,p 2,m 3],
   [.fixed 4 [.cycle 9, .braid 0 0 3], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0,p 0,p 0,p 1,m 0,m 0,m 1,m 0,m 0,m 3,p 2,m 1,m 3,p 2],
   [.fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0,p 0,p 0,p 1,m 0,m 0,m 1,m 0,m 0,p 2,m 1,m 3,p 2,m 3],
   [.fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]])
]

theorem checkedPaths : checkReplayTableFor shorteningTarget paths = true := by decide +kernel


private def orders : List (List Nat) := [
  [0, 0, 0, 0, 1, 3, 2, 1, 0, 0, 0, 1, 3, 2],
  [0, 0, 0, 0, 1, 2, 1, 0, 0, 0, 1, 3, 2, 3],
  [0, 0, 0, 0, 1, 1, 0, 0, 0, 3, 2, 1, 3, 2],
  [0, 0, 0, 0, 1, 1, 0, 0, 0, 2, 1, 3, 2, 3],
  [0, 0, 0, 1, 0, 0, 2, 1, 0, 0, 3, 2, 1, 3],
  [0, 0, 0, 1, 0, 0, 3, 2, 1, 0, 0, 1, 3, 2],
  [0, 0, 0, 1, 0, 0, 2, 1, 0, 0, 1, 3, 2, 3],
  [0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 2, 1, 3, 2],
  [0, 0, 0, 1, 0, 0, 1, 0, 0, 2, 1, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1, 3, 2],
  [0, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 2, 1, 3, 2],
  [0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 1, 3, 2, 3],
  [0, 0, 0, 0, 0, 1, 3, 2, 1, 0, 0, 1, 3, 2],
  [0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 1, 3, 2, 3],
  [0, 0, 0, 0, 0, 1, 1, 0, 0, 3, 2, 1, 3, 2],
  [0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 0, 3, 2, 1, 0, 3, 2, 1],
  [0, 0, 0, 0, 1, 0, 0, 2, 1, 0, 3, 2, 1, 3],
  [0, 0, 0, 0, 1, 0, 0, 3, 2, 1, 0, 1, 3, 2],
  [0, 0, 0, 0, 1, 0, 0, 2, 1, 0, 1, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 3, 2],
  [0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 1, 3, 2, 3],
  [0, 0, 0, 0, 0, 0, 1, 3, 2, 1, 0, 1, 3, 2],
  [0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 1, 3, 2, 3],
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 2, 1, 3, 2],
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 0, 0, 3, 2, 1, 3, 2, 1],
  [0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 3, 2, 1, 3],
  [0, 0, 0, 0, 1, 0, 0, 0, 3, 2, 1, 1, 3, 2],
  [0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 1, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 0, 0, 1, 3, 2, 1, 3, 2],
  [0, 0, 0, 0, 1, 0, 0, 0, 1, 2, 1, 3, 2, 3],
  [0, 0, 0, 0, 0, 1, 0, 0, 3, 2, 1, 3, 2, 1],
  [0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 3, 2, 1, 3],
  [0, 0, 0, 0, 0, 1, 0, 0, 3, 2, 1, 1, 3, 2],
  [0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 1, 3, 2, 3],
  [0, 0, 0, 0, 0, 1, 0, 0, 1, 3, 2, 1, 3, 2],
  [0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 1, 3, 2, 3],
  [0, 0, 0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 2, 1],
  [0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 3, 2, 1, 3],
  [0, 0, 0, 0, 0, 0, 1, 0, 3, 2, 1, 1, 3, 2],
  [0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 1, 3, 2, 3],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 3, 2, 1, 3, 2],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 1, 3, 2, 3]
]

def batchOrders (offset : Nat) : List (List Nat) :=
  (orders.drop offset).take (if offset = 5 then 2 else if offset = 7 then 3 else 5)

def offsets : List Nat := [0,5,7,10,15,20,25,30,35,40]

def rejects := checkFivePackedOrder hints paths

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem orders_eq : ordersFromSeeds 4 2 [7,3,2,2] (maximalRunSeeds [7,3,2,2] 2) = orders := by
  decide +kernel

private theorem batches_eq : offsets.flatMap batchOrders = orders := by decide +kernel

theorem mem_batch {r : List Nat} (listed : r ∈ ordersFor 4 [7,3,2,2]) :
    ∃ offset ∈ offsets, r ∈ batchOrders offset := by
  rw [ordersFor_eq_maximalRunSeeds 4 2 [7,3,2,2] (by decide) (by decide), orders_eq, ← batches_eq] at listed
  exact List.mem_flatMap.mp listed

end Jones.FourteenCrossing.Five7322
