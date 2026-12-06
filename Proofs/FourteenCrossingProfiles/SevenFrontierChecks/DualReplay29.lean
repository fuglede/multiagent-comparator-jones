import Proofs.FourteenCrossingSevenSigningBatches

/-! A shortening through a conjugate band presentation. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def dualReplay29 : SevenShortening :=
  ⟨[p 0, p 0, m 1, p 0, m 2, m 1, m 3, m 2, p 4, p 3, m 5, p 4, p 3, m 5], .band false [m 3, m 5, p 5, p 4, p 3, p 2, m 1, m 2, m 3, m 4, m 5, m 2, m 5, p 5, p 4, p 3, p 2, m 1, m 2, m 3, m 4, m 5, p 4, p 3, m 2, m 3, m 4, p 5, p 4, p 3, p 2, m 1, m 2, m 3, m 4, m 5, p 1, m 0, m 1, p 1, m 0, m 1, p 1, m 0, m 1, m 3, m 0, p 4, p 3, m 2, m 3, m 4, p 4, p 3, p 2, p 1, m 0, m 1, m 2, m 3, m 4, m 0] [⟨3,4,.positive⟩,⟨0,2,.positive⟩,⟨3,4,.positive⟩,⟨2,3,.positive⟩,⟨0,4,.positive⟩,⟨1,3,.positive⟩,⟨1,2,.negative⟩,⟨3,5,.negative⟩,⟨5,6,.negative⟩,⟨0,1,.negative⟩,⟨2,3,.negative⟩,⟨3,5,.negative⟩] [.rewrite 5 [⟨1,2,.negative⟩,⟨2,3,.positive⟩],.trim 6,.rewrite 4 [⟨3,4,.positive⟩,⟨0,2,.positive⟩],.rewrite 2 [⟨0,4,.positive⟩,⟨2,3,.positive⟩],.rewrite 10 [⟨2,4,.positive⟩,⟨0,2,.positive⟩],.rewrite 5 [⟨0,1,.negative⟩,⟨3,5,.negative⟩],.rewrite 3 [⟨4,5,.positive⟩,⟨3,5,.negative⟩],.rewrite 10 [⟨4,5,.positive⟩,⟨2,3,.negative⟩],.rewrite 10 [⟨4,5,.positive⟩,⟨3,4,.negative⟩],.rewrite 10 [⟨4,5,.positive⟩,⟨0,1,.negative⟩],.rewrite 1 [⟨3,4,.negative⟩,⟨0,1,.negative⟩],.rewrite 1 [⟨2,3,.negative⟩,⟨0,1,.negative⟩],.rewrite 1 [⟨3,5,.negative⟩,⟨0,1,.negative⟩],.rewrite 1 [⟨3,4,.positive⟩,⟨0,1,.negative⟩],.rewrite 1 [⟨2,4,.positive⟩,⟨0,1,.negative⟩],.rewrite 1 [⟨0,2,.positive⟩,⟨1,2,.negative⟩],.trim 0,.rewrite 3 [⟨3,4,.positive⟩,⟨1,2,.positive⟩],.rewrite 1 [⟨2,3,.negative⟩,⟨1,3,.positive⟩],.rewrite 1 [⟨1,2,.negative⟩,⟨2,3,.positive⟩],.rewrite 1 [⟨3,4,.negative⟩,⟨2,3,.positive⟩]]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem dualReplay29_checked : dualReplay29.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier
