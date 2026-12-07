import Proofs.FourteenCrossingSevenSigningBatches

/-! A shortening through a conjugate band presentation. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def dualReplay24 : SevenShortening :=
  ⟨[p 0, m 1, p 0, p 2, m 1, p 2, m 3, p 2, m 4, p 3, m 2, p 5, m 4, p 5], .band false [p 5, p 4, p 2, p 0, p 4, p 3, p 2, p 1, m 2, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, m 5, p 5, p 3, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, p 4, p 4, p 5, p 4, p 3, p 2, m 3, m 4, m 5, p 5, p 2, p 4, p 3, m 4, p 5] [⟨1,3,.negative⟩,⟨3,6,.negative⟩,⟨0,1,.negative⟩,⟨4,6,.negative⟩,⟨4,5,.positive⟩,⟨3,4,.positive⟩,⟨1,2,.positive⟩,⟨5,6,.positive⟩,⟨2,3,.positive⟩,⟨0,4,.positive⟩] [.rewrite 1 [⟨0,1,.negative⟩,⟨3,6,.negative⟩],.rewrite 2 [⟨5,6,.positive⟩,⟨4,6,.negative⟩],.rewrite 9 [⟨5,6,.positive⟩,⟨3,5,.negative⟩],.rewrite 7 [⟨1,3,.negative⟩,⟨0,4,.positive⟩],.rewrite 1 [⟨0,1,.negative⟩,⟨1,4,.positive⟩],.trim 0,.rewrite 8 [⟨0,3,.positive⟩,⟨2,3,.negative⟩],.rewrite 6 [⟨4,5,.positive⟩,⟨0,1,.positive⟩],.rewrite 2 [⟨0,3,.positive⟩,⟨1,2,.positive⟩],.rewrite 8 [⟨1,3,.positive⟩,⟨0,1,.positive⟩],.trim 0,.rewrite 5 [⟨3,4,.positive⟩,⟨1,2,.positive⟩],.rewrite 7 [⟨3,4,.positive⟩,⟨2,3,.negative⟩]]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem dualReplay24_checked : dualReplay24.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier
