import Proofs.FourteenCrossingSevenSigningBatches

/-! A shortening through a conjugate band presentation. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def dualReplay1 : SevenShortening :=
  ⟨[p 0, m 1, p 0, m 1, m 2, m 1, p 3, p 2, m 4, p 3, p 5, m 4, p 3, p 5], .band false [p 3, p 4, p 3, p 2, m 3, m 4, p 5, p 4, p 3, p 2, p 1, m 2, m 3, m 4, m 5, p 0, p 3, p 1, p 2, p 1, p 0, m 1, m 2, p 4, p 3, p 1, p 0, p 4, p 3, m 4, p 2, p 0, p 5, p 2, p 1, p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 5, p 3, p 4, p 3, p 2, m 3, m 4, p 5, p 3, p 2, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, p 4, p 2, p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 4, p 3, p 5, p 4, p 3, p 2, m 3, m 4, m 5, p 5, p 5] [⟨2,4,.negative⟩,⟨1,5,.negative⟩,⟨3,6,.positive⟩,⟨2,3,.positive⟩,⟨0,1,.positive⟩,⟨1,4,.negative⟩,⟨4,5,.negative⟩,⟨5,6,.positive⟩,⟨1,3,.positive⟩,⟨0,1,.positive⟩] [.rewrite 7 [⟨1,3,.positive⟩,⟨5,6,.positive⟩],.rewrite 9 [⟨1,3,.positive⟩,⟨4,5,.negative⟩],.rewrite 9 [⟨3,4,.positive⟩,⟨1,4,.negative⟩],.rewrite 1 [⟨4,5,.negative⟩,⟨1,5,.negative⟩],.rewrite 2 [⟨0,1,.positive⟩,⟨5,6,.positive⟩],.rewrite 9 [⟨0,1,.positive⟩,⟨0,5,.negative⟩],.rewrite 2 [⟨2,4,.negative⟩,⟨5,6,.positive⟩],.rewrite 1 [⟨1,6,.negative⟩,⟨5,6,.positive⟩],.rewrite 3 [⟨0,1,.positive⟩,⟨2,3,.positive⟩],.rewrite 9 [⟨0,1,.positive⟩,⟨3,6,.positive⟩],.rewrite 9 [⟨0,1,.positive⟩,⟨5,6,.positive⟩],.rewrite 9 [⟨0,1,.positive⟩,⟨0,6,.negative⟩],.rewrite 9 [⟨0,1,.positive⟩,⟨2,4,.negative⟩],.rewrite 1 [⟨0,6,.negative⟩,⟨2,4,.negative⟩],.rewrite 1 [⟨5,6,.positive⟩,⟨2,4,.negative⟩],.rewrite 2 [⟨2,3,.positive⟩,⟨2,6,.positive⟩],.rewrite 9 [⟨3,4,.positive⟩,⟨2,4,.negative⟩],.rewrite 1 [⟨2,6,.positive⟩,⟨4,6,.negative⟩],.trim 2,.rewrite 2 [⟨0,1,.positive⟩,⟨3,4,.negative⟩],.rewrite 5 [⟨2,3,.positive⟩,⟨4,5,.positive⟩],.rewrite 1 [⟨3,5,.negative⟩,⟨3,4,.positive⟩],.turn 0 1,.rewrite 0 [⟨2,4,.positive⟩,⟨3,4,.positive⟩],.rewrite 1 [⟨0,1,.positive⟩,⟨3,4,.positive⟩],.turn 0 8,.rewrite 2 [],.rewrite 3 [⟨3,5,.negative⟩,⟨2,5,.positive⟩],.trim 3,.turn 3 0]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem dualReplay1_checked : dualReplay1.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier
