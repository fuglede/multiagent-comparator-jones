import Proofs.FourteenCrossingProfileBatches

/-! Detection for the five-strand 6, 2, 2, 4 profile. -/

namespace Jones.FourteenCrossing.Five6224

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

private def paths : ShorteningTable 4 := [
  ([p 0, p 0, p 0, p 0, p 0, m 1, m 0, m 2, p 1, m 3, m 3, m 3, p 2, m 3],
   [.fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, p 0, p 1, m 0, m 2, m 1, m 3, m 3, m 3, p 2, m 3],
   [.flype 0 5 6 true, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 1 1 1], .fixed 4 [.cycle 2, .braid 1 5 6], .fixed 4 [.cycle 1, .braid 0 0 6], .fixed 4 [.cycle 1, .braid 0 0 6], .trim 1 false]),
  ([p 0, p 0, p 0, p 0, p 0, m 1, m 0, m 2, p 1, m 3, p 2, m 3, m 3, m 3],
   [.fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 3 3 3], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, p 0, p 1, m 0, m 2, m 1, m 3, p 2, m 3, m 3, m 3],
   [.flype 0 5 6 true, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 3, .exposeCycle 4], .fixed 4 [.cycle 0, .exposeCycle 5], .fixed 4 [.cycle 4, .braid 0 0 3], .fixed 4 [.cycle 8, .braid 0 0 4], .fixed 4 [.cycle 11, .cancel 0 2]])
]

private theorem checkedPaths : checkReplayTableFor shorteningTarget paths = true := by decide +kernel

def hints (r : List Nat) : List LoweringHint := loweringHints (decodeIndices 4 r)

private def orders : List (List Nat) :=
  ordersFromReflectedSeeds 4 2 [6,2,2,4] (maximalRunSeeds [6,2,2,4] 2)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem allOrdersChecked : orders.all (checkFivePackedOrder hints paths) = true := by
  decide +kernel

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [6,2,2,4]) hints := by
  intro r listed w eligible knot unit
  rw [ordersFor_eq_reflectedSeeds 4 2 [6,2,2,4] (by decide) (by decide)] at listed
  exact detects_of_fivePackedOrder checkedPaths (List.all_eq_true.mp allOrdersChecked r listed)
    eligible knot unit

end Jones.FourteenCrossing.Five6224
