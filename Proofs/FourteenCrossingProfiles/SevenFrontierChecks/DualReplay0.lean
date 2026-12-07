import Proofs.FourteenCrossingSevenSigningBatches

/-! A shortening through a conjugate band presentation. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def dualReplay0 : SevenShortening :=
  ⟨[p 0, m 1, p 0, m 1, m 2, m 1, p 3, m 4, p 3, p 2, p 5, m 4, p 3, p 5], .band false [p 5, p 2, p 1, p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 5, p 3, p 2, p 1, p 0, m 1, m 2, p 3, p 4, p 3, p 2, m 3, m 4, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, m 5, p 5, p 4, p 2, p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 3, p 4, p 3, m 4, p 5, p 4, p 3, p 2, m 3, m 4, m 5, p 5, p 4, p 3, p 2, m 3, m 4, p 5] [⟨4,6,.negative⟩,⟨0,3,.negative⟩,⟨4,5,.positive⟩,⟨3,6,.positive⟩,⟨2,3,.positive⟩,⟨5,6,.positive⟩,⟨2,3,.positive⟩,⟨1,4,.positive⟩,⟨0,2,.negative⟩,⟨2,6,.negative⟩] [.trim 1,.rewrite 0 [⟨0,5,.negative⟩,⟨0,1,.negative⟩],.rewrite 5 [⟨1,2,.positive⟩,⟨1,5,.positive⟩],.rewrite 6 [⟨0,2,.negative⟩,⟨3,5,.negative⟩],.rewrite 1 [⟨4,5,.positive⟩,⟨3,5,.negative⟩],.trim 3,.turn 2 0]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem dualReplay0_checked : dualReplay0.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier
