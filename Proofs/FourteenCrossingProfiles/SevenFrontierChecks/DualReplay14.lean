import Proofs.FourteenCrossingSevenSigningBatches

/-! A shortening through a conjugate band presentation. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def dualReplay14 : SevenShortening :=
  ⟨[p 0, m 1, p 0, m 1, p 2, m 1, p 3, m 4, p 3, m 2, p 5, m 4, p 3, p 5], .band false [p 5, p 4, m 5, p 2, p 3, p 2, p 1, m 2, m 3, p 0, p 4, p 2, p 1, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, m 5, p 3, p 2, m 3, p 4, p 3, p 2, p 1, m 2, m 3, m 4, p 0, p 5, p 4, m 5, p 3, p 2, m 3, p 0, p 4, p 5, p 4, p 3, m 4, m 5, p 2, p 1, p 4, p 3, p 2, p 1, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, m 5, p 5, p 4, m 5, p 2, p 0, p 5, p 4, m 5, p 3, p 2, p 1, m 2, p 3, p 4, p 3, p 2, m 3, m 4, p 1, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, m 5, p 4, p 3, p 2, p 1, m 2, m 3, p 3, p 2, m 3, p 4, p 2, p 5, p 4, p 3, m 4, p 5, p 3] [⟨1,3,.negative⟩,⟨4,5,.negative⟩,⟨2,4,.negative⟩,⟨4,6,.negative⟩,⟨5,6,.positive⟩,⟨3,5,.positive⟩,⟨0,2,.positive⟩,⟨5,6,.positive⟩,⟨2,4,.positive⟩,⟨0,2,.positive⟩] [.trim 1,.trim 2]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem dualReplay14_checked : dualReplay14.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier
