import Proofs.FourteenCrossingSevenSigningBatches

/-! A shortening through a conjugate band presentation. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def dualReplay8 : SevenShortening :=
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, p 3, p 2, m 4, m 3, p 2, p 5, m 4, p 5], .band false [p 5, p 3, p 1, p 2, p 1, p 0, m 1, m 2, p 4, p 3, p 1, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, m 5, p 4, p 3, m 4, p 2, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, m 5, p 5, p 2, p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 5, p 3, p 4, p 3, p 2, m 3, m 4, p 0, p 5, p 3, p 1, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, p 4, p 1, p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 4, p 5, p 4, p 3, p 2, m 3, m 4, m 5, p 5, p 2, p 5] [⟨4,6,.negative⟩,⟨0,2,.negative⟩,⟨1,4,.negative⟩,⟨4,6,.negative⟩,⟨4,5,.positive⟩,⟨1,3,.positive⟩,⟨0,1,.positive⟩,⟨3,4,.positive⟩,⟨2,5,.positive⟩,⟨0,1,.positive⟩] [.rewrite 0 [⟨0,2,.negative⟩,⟨4,6,.negative⟩],.rewrite 9 [⟨1,2,.negative⟩,⟨0,1,.positive⟩],.rewrite 4 [⟨5,6,.positive⟩,⟨4,6,.negative⟩],.rewrite 9 [⟨5,6,.positive⟩,⟨1,4,.negative⟩],.rewrite 9 [⟨5,6,.positive⟩,⟨4,5,.negative⟩],.rewrite 3 [⟨1,3,.positive⟩,⟨4,6,.negative⟩],.rewrite 9 [⟨3,4,.positive⟩,⟨1,4,.negative⟩],.rewrite 1 [⟨4,6,.negative⟩,⟨1,6,.negative⟩],.rewrite 1 [⟨0,1,.positive⟩,⟨0,6,.negative⟩],.rewrite 3 [⟨1,5,.negative⟩,⟨2,5,.positive⟩],.trim 2,.rewrite 8 [⟨0,1,.positive⟩,⟨0,4,.negative⟩],.rewrite 1 [⟨0,5,.positive⟩,⟨0,4,.negative⟩],.turn 0 6,.rewrite 0 [⟨2,3,.positive⟩,⟨0,5,.negative⟩],.rewrite 1 [⟨1,5,.positive⟩,⟨0,5,.negative⟩],.turn 0 8,.rewrite 2 [],.rewrite 3 [⟨0,1,.positive⟩,⟨3,5,.negative⟩],.rewrite 2 [⟨1,5,.positive⟩,⟨2,3,.positive⟩],.rewrite 6 [⟨1,3,.positive⟩,⟨3,5,.negative⟩],.trim 5,.turn 3 0]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem dualReplay8_checked : dualReplay8.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier
