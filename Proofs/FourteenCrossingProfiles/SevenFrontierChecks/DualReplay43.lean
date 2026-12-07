import Proofs.FourteenCrossingSevenSigningBatches

/-! A shortening through a conjugate band presentation. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def dualReplay43 : SevenShortening :=
  ⟨[p 0, p 0, m 1, p 0, p 2, m 1, p 3, m 2, m 4, p 3, m 4, p 5, m 4, p 5], .band false [p 4, p 5, p 4, p 3, m 4, m 5, p 5, p 5] [⟨3,5,.negative⟩,⟨1,2,.negative⟩,⟨3,5,.negative⟩,⟨0,1,.negative⟩,⟨2,4,.negative⟩,⟨4,6,.negative⟩,⟨3,4,.positive⟩,⟨1,6,.positive⟩,⟨4,5,.positive⟩,⟨1,3,.positive⟩,⟨0,6,.positive⟩,⟨2,4,.positive⟩,⟨0,6,.positive⟩,⟨4,6,.positive⟩] [.rewrite 4 [⟨2,6,.negative⟩,⟨2,4,.negative⟩],.turn 1 0,.stabilize 0 .positive,.rewrite 2 [⟨4,5,.positive⟩,⟨3,4,.negative⟩],.rewrite 7 [⟨1,5,.positive⟩,⟨0,1,.positive⟩],.rewrite 7 [⟨4,5,.positive⟩,⟨0,3,.negative⟩],.rewrite 2 [⟨0,2,.positive⟩,⟨3,4,.negative⟩],.rewrite 14 [⟨2,3,.positive⟩,⟨0,3,.negative⟩],.rewrite 2 [⟨5,6,.positive⟩,⟨3,4,.negative⟩],.rewrite 1 [⟨2,3,.positive⟩,⟨3,4,.negative⟩],.rewrite 13 [⟨5,6,.positive⟩,⟨0,3,.negative⟩],.rewrite 1 [⟨2,3,.positive⟩,⟨0,2,.negative⟩],.rewrite 1 [⟨3,4,.negative⟩,⟨0,2,.negative⟩],.rewrite 1 [⟨1,2,.positive⟩,⟨0,2,.negative⟩],.turn 0 8,.rewrite 0 [⟨6,7,.positive⟩,⟨1,2,.negative⟩],.rewrite 1 [⟨4,5,.positive⟩,⟨1,2,.negative⟩],.turn 0 14,.rewrite 2 [⟨1,3,.positive⟩,⟨1,2,.negative⟩],.turn 0 13,.rewrite 3 [⟨5,6,.positive⟩,⟨1,2,.negative⟩],.turn 0 12,.rewrite 4 [⟨1,3,.positive⟩,⟨1,2,.negative⟩],.turn 0 11,.rewrite 5 [⟨3,4,.negative⟩,⟨1,2,.negative⟩],.turn 0 10,.rewrite 6 [],.trim 7,.rewrite 0 [⟨1,3,.positive⟩,⟨4,5,.positive⟩],.rewrite 10 [⟨4,6,.negative⟩,⟨2,3,.negative⟩],.rewrite 1 [⟨1,2,.positive⟩,⟨2,3,.negative⟩],.rewrite 1 [⟨4,5,.positive⟩,⟨2,3,.negative⟩],.rewrite 1 [⟨5,6,.positive⟩,⟨2,3,.negative⟩],.rewrite 1 [⟨1,2,.positive⟩,⟨2,3,.negative⟩],.rewrite 2 [⟨0,2,.negative⟩,⟨3,4,.negative⟩],.rewrite 1 [⟨3,5,.positive⟩,⟨4,5,.negative⟩],.rewrite 1 [⟨1,4,.positive⟩,⟨4,5,.negative⟩],.rewrite 10 [⟨3,5,.positive⟩,⟨0,2,.negative⟩],.rewrite 11 [⟨2,5,.positive⟩,⟨2,3,.negative⟩],.trim 3,.rewrite 5 [⟨1,2,.positive⟩,⟨3,5,.negative⟩],.rewrite 1 [⟨4,5,.positive⟩,⟨3,5,.negative⟩],.rewrite 1 [⟨4,5,.positive⟩,⟨3,4,.negative⟩],.rewrite 1 [⟨1,2,.positive⟩,⟨3,4,.negative⟩],.rewrite 1 [⟨2,3,.positive⟩,⟨3,4,.negative⟩],.rewrite 6 [⟨1,2,.positive⟩,⟨3,5,.negative⟩],.rewrite 1 [⟨4,5,.positive⟩,⟨3,4,.negative⟩],.rewrite 8 [⟨0,1,.positive⟩,⟨3,4,.negative⟩],.rewrite 10 [⟨0,1,.positive⟩,⟨0,3,.positive⟩],.rewrite 10 [⟨1,2,.positive⟩,⟨0,2,.negative⟩],.rewrite 1 [⟨0,3,.positive⟩,⟨2,3,.negative⟩],.trim 0]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem dualReplay43_checked : dualReplay43.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier
