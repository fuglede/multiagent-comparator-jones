import Proofs.FourteenCrossingProfileBatches

/-! Checked Artin shortenings for the 3, 2, 6, 3 profile. -/

namespace Jones.FourteenCrossing.Five3263

open ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths10 : ShorteningTable 4 := [
  ([p 0, p 0, m 1, p 0, m 2, m 1, m 3, m 2, m 2, m 2, p 3, p 2, p 2, m 3],
   [.fixed 4 [.cycle 9, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 3, m 2, m 2, m 2, m 3, p 2, p 2, m 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, m 2, m 2, m 2, m 3, p 2, p 2, m 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 3, p 2, p 2, p 2, p 3, m 2, m 2, m 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 2, p 2, p 2, p 3, m 2, m 2, m 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, m 2, p 1, p 3, m 2, m 2, m 2, p 3, m 2, m 2, m 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, p 1, p 3, p 2, p 2, p 2, m 3, m 2, m 2, m 3],
   [.fixed 4 [.cycle 9, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, m 2, p 1, p 3, p 2, p 2, p 2, m 3, m 2, m 2, m 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 3, p 2, p 2, p 2, m 3, m 2, m 2, m 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, m 1, p 3, p 2, p 2, p 2, m 3, m 2, m 2, m 3],
   [.fixed 4 [.cycle 9, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 2, p 2, p 2, m 3, m 2, m 2, m 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, p 2, p 1, p 3, m 2, m 2, m 2, m 3, m 2, m 2, m 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 2, m 3, m 2, m 2, p 3, p 2, p 2, p 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, m 3, m 2, m 2, p 3, p 2, p 2, p 3],
   [.fixed 4 [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 2, m 3, m 2, m 2, m 3, p 2, p 2, p 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, m 3, m 2, m 2, m 3, p 2, p 2, p 3],
   [.fixed 4 [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, p 0, p 2, m 1, p 2, p 3, m 2, m 2, m 3, m 2, m 2, p 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 2, p 3, m 2, m 2, m 3, m 2, m 2, p 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, p 3, m 2, m 2, m 3, m 2, m 2, p 3],
   [.fixed 4 [.cycle 9, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 2, m 1, p 2, m 3, m 2, m 2, m 3, m 2, m 2, p 3],
   [.fixed 4 [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, p 0, m 2, p 1, m 2, m 3, m 2, m 2, p 3, p 2, p 2, m 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, p 1, m 2, m 3, m 2, m 2, p 3, p 2, p 2, m 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 2, p 3, p 2, p 2, p 3, m 2, m 2, m 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, p 3, p 2, p 2, p 3, m 2, m 2, m 3],
   [.fixed 4 [.cycle 9, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, p 0, m 2, p 1, m 2, m 3, p 2, p 2, p 3, m 2, m 2, m 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, p 1, m 2, m 3, p 2, p 2, p 3, m 2, m 2, m 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 2, p 3, p 2, p 2, m 3, m 2, m 2, m 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, p 3, p 2, p 2, m 3, m 2, m 2, m 3],
   [.fixed 4 [.cycle 9, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 2, m 1, p 2, p 3, m 2, m 2, m 3, m 2, m 2, m 3],
   [.fixed 4 [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, m 2, m 3, p 2, m 3, m 2, m 2, p 3],
   [.flype 0 2 3 true, .fixed 4 [.cycle 2, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 8], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, m 2, p 3, m 2, p 3, p 2, p 2, m 3],
   [.flype 0 2 3 true, .fixed 4 [.cycle 2, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 8], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, m 2, m 2, m 3, m 3, p 2, p 2, m 3],
   [.flype 0 2 3 true, .fixed 4 [.cycle 2, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 8], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, m 2, m 2, p 3, p 3, m 2, m 2, m 3],
   [.flype 9 2 4 false, .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, m 2, m 3, p 2, p 2, p 3, m 2, p 3],
   [.fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, m 2, p 3, m 2, m 2, m 3, p 2, m 3],
   [.flype 0 2 3 true, .fixed 4 [.cycle 2, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 8], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, m 2, p 1, m 3, m 2, m 2, m 2, m 2, m 2, p 3, p 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 2 2 2], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 2, p 3, m 2, m 2, m 2, m 2, p 3, p 3],
   [.fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 2 2 2], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, p 3, m 2, m 2, m 2, m 2, p 3, p 3],
   [.flype 0 2 3 true, .fixed 4 [.cycle 2, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 8], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, m 2, m 2, m 3, m 2, m 2, p 3, p 3],
   [.fixed 4 [.cycle 8, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, m 2, m 2, m 3, p 2, p 2, m 3, m 3],
   [.flype 0 2 3 true, .fixed 4 [.cycle 2, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 8], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths10_checked : checkReplayTableFor shorteningTarget paths10 = true := by decide +kernel

end Jones.FourteenCrossing.Five3263
