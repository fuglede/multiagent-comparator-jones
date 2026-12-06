import Proofs.FourteenCrossingProfileBatches

/-! Checked Artin shortenings for the 2, 6, 4, 2 profile. -/

namespace Jones.FourteenCrossing.Five2642

open ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths6 : ShorteningTable 4 := [
  ([p 0, p 1, p 2, p 1, m 0, p 1, m 3, p 2, m 1, m 1, m 1, p 2, m 3, m 2],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, m 1, p 2, p 1, m 0, p 1, m 3, p 2, p 1, p 1, p 1, m 2, m 3, m 2],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, m 1, m 2, p 1, m 0, p 1, m 3, p 2, p 1, p 1, p 1, m 2, m 3, m 2],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, m 1, p 0, m 1, m 1, p 2, p 3, p 2, m 1, p 2, p 1, p 3, p 2, m 1],
   [.fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 6]]),
  ([p 0, m 1, p 0, m 1, m 1, p 2, p 1, p 3, p 2, m 1, p 2, p 3, p 2, m 1],
   [.fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, m 1, p 0, p 2, m 1, m 3, m 2, m 1, m 1, p 2, p 1, p 1, m 2, m 3],
   [.fixed 4 [.cycle 8, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, p 2, m 3, m 2, p 1, p 1, p 2, p 1, p 1, m 2, m 3],
   [.fixed 4 [.cycle 8, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, p 2, m 3, p 2, p 1, p 1, m 2, m 1, m 1, m 2, m 3],
   [.fixed 4 [.cycle 8, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 2, m 2, p 1, p 1, p 2, p 1, p 1, m 3, p 2, m 3],
   [.fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 2, m 1, m 1, p 2, p 1, m 3, p 2, p 1, p 1, m 3, p 2],
   [.fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 2, m 1, m 1, m 2, p 1, m 3, p 2, p 1, p 1, m 3, p 2],
   [.fixed 4 [.cycle 12, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 9, .braid 0 0 1], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, m 1, p 0, m 1, m 2, p 1, m 3, p 2, p 1, m 3, p 2, m 1, m 1, m 2],
   [.fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 8, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 1], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 2], .fixed 4 [.cycle 10, .braid 1 1 2], .fixed 4 [.cycle 4, .braid 0 0 6], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 false]),
  ([p 0, m 1, p 0, m 1, m 2, m 1, p 3, p 2, m 1, p 2, p 1, p 1, p 3, p 2],
   [.fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 9, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 9, .braid 0 0 1], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, m 1, p 0, m 2, m 1, m 1, m 1, p 2, p 3, m 2, p 1, p 1, p 3, p 2],
   [.fixed 4 [.cycle 12, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 9, .braid 0 0 1], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, m 1, p 0, m 1, p 2, p 3, m 2, p 1, p 1, p 1, m 2, m 1, p 3, m 2],
   [.fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 4]]),
  ([p 0, m 1, p 0, m 2, p 1, p 1, p 2, m 1, m 1, m 2, m 1, m 3, p 2, m 3],
   [.fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 2, m 1, m 1, m 1, m 3, p 2, p 1, m 3, p 2, m 1, p 2],
   [.fixed 4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 0, .exposeCycle 3], .fixed 4 [.cycle 2, .exposeCycle 1], .fixed 4 [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 1 1 2], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, m 1, p 0, m 2, m 1, m 1, m 1, p 2, p 1, m 3, p 2, m 1, m 3, p 2],
   [.fixed 4 [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 2, m 1, m 1, p 2, p 1, m 3, p 2, p 1, m 3, m 2],
   [.fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 2, m 1, m 1, p 2, m 1, p 2, p 1, m 3, p 2, m 3],
   [.fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 1, m 1, p 2, p 3, p 2, m 1, p 2, p 1, p 3, p 2],
   [.fixed 4 [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 6]]),
  ([p 0, m 1, p 0, m 1, m 2, m 1, m 1, m 2, p 1, p 1, m 3, p 2, m 3, p 2],
   [.fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 2, p 1, p 1, p 2, p 1, p 1, m 3, p 2, m 3, m 2],
   [.fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 2, m 1, m 1, m 2, p 1, p 1, p 2, m 3, p 2, m 3],
   [.fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 2, p 1, p 1, p 2, p 1, p 1, m 2, m 3, p 2, m 3],
   [.fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 1, m 1, p 2, p 1, p 3, p 2, m 1, p 2, p 3, p 2],
   [.fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths6_checked : checkReplayTableFor shorteningTarget paths6 = true := by decide +kernel

end Jones.FourteenCrossing.Five2642
