import Proofs.FourteenCrossingSevenSigningBatches

/-! A shortening through a conjugate band presentation. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def dualReplay53 : SevenShortening :=
  ⟨[p 0, p 0, p 1, m 0, m 2, p 1, p 3, m 2, p 1, p 4, m 3, m 5, p 4, m 5], .band false [p 4, p 5, p 4, p 3, p 2, m 3, m 4, m 5, p 4, p 3, m 4, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, m 5, p 1, p 0, m 1, p 2, p 5, p 4, p 3, p 2, p 1, m 2, m 3, m 4, m 5, p 4, p 3, m 4, p 5, p 4, p 3, p 2, p 1, m 2, m 3, m 4, m 5, p 5, p 4, m 5, p 1, p 5, p 4, m 5] [⟨3,5,.negative⟩,⟨0,1,.negative⟩,⟨2,3,.negative⟩,⟨3,5,.negative⟩,⟨5,6,.positive⟩,⟨1,6,.positive⟩,⟨1,3,.positive⟩,⟨0,5,.positive⟩,⟨5,6,.positive⟩,⟨2,4,.positive⟩] [.trim 4,.trim 2,.rewrite 6 [⟨0,1,.negative⟩,⟨2,3,.negative⟩],.rewrite 7 [⟨0,1,.negative⟩,⟨3,4,.positive⟩],.rewrite 7 [⟨0,1,.negative⟩,⟨1,3,.positive⟩],.rewrite 7 [⟨0,2,.negative⟩,⟨1,2,.positive⟩],.rewrite 1 [⟨2,3,.positive⟩,⟨1,2,.positive⟩],.trim 0]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem dualReplay53_checked : dualReplay53.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier
