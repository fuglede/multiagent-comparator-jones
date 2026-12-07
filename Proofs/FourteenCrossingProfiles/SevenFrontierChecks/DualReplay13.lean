import Proofs.FourteenCrossingSevenSigningBatches

/-! A shortening through a conjugate band presentation. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def dualReplay13 : SevenShortening :=
  ⟨[p 0, m 1, p 0, m 1, p 2, m 1, p 3, m 4, p 3, m 2, p 3, p 5, m 4, p 5], .band false [p 4, p 5, p 4, p 3, m 4, m 5, p 2, p 0, p 4, p 3, p 2, p 1, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, m 5, p 5, p 4, m 5, p 2, p 0, p 5, p 4, m 5, p 2, p 3, p 2, p 1, m 2, m 3, p 4, p 3, p 1, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, m 5, p 3, p 4, p 3, p 2, p 1, m 2, m 3, m 4, p 4, p 3, p 2, m 3, p 4, p 2, p 5, p 4, p 3, m 4, p 4, p 3, m 4, p 5] [⟨3,5,.negative⟩,⟨1,6,.negative⟩,⟨5,6,.positive⟩,⟨2,4,.positive⟩,⟨0,1,.positive⟩,⟨4,5,.positive⟩,⟨2,6,.positive⟩,⟨0,1,.positive⟩,⟨0,3,.negative⟩,⟨5,6,.negative⟩] [.rewrite 8 [⟨5,6,.negative⟩,⟨0,3,.negative⟩],.rewrite 1 [⟨3,5,.negative⟩,⟨0,5,.negative⟩],.trim 3,.rewrite 3 [⟨0,1,.positive⟩,⟨2,3,.positive⟩],.rewrite 2 [⟨2,5,.positive⟩,⟨3,4,.positive⟩],.rewrite 8 [⟨3,5,.positive⟩,⟨2,3,.positive⟩],.trim 2,.rewrite 5 [⟨0,1,.positive⟩,⟨3,4,.positive⟩],.rewrite 7 [⟨0,1,.positive⟩,⟨0,4,.negative⟩],.turn 3 0]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem dualReplay13_checked : dualReplay13.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier
