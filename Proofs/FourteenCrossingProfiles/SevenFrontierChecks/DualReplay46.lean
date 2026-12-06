import Proofs.FourteenCrossingSevenSigningBatches

/-! A shortening through a conjugate band presentation. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def dualReplay46 : SevenShortening :=
  ⟨[p 0, p 0, m 1, p 0, p 2, m 1, p 3, p 2, p 4, m 3, m 5, p 4, m 3, m 5], .band false [p 3, p 5, p 4, m 5] [⟨1,2,.negative⟩,⟨4,5,.negative⟩,⟨0,1,.negative⟩,⟨3,4,.negative⟩,⟨2,5,.negative⟩,⟨1,5,.positive⟩,⟨1,2,.positive⟩,⟨0,5,.positive⟩,⟨2,3,.positive⟩,⟨0,5,.positive⟩,⟨3,5,.positive⟩,⟨2,6,.positive⟩] [.trim 6,.rewrite 4 [⟨1,2,.positive⟩,⟨2,5,.negative⟩],.rewrite 1 [⟨1,2,.positive⟩,⟨1,5,.negative⟩],.rewrite 1 [⟨0,1,.positive⟩,⟨1,5,.negative⟩],.turn 0 7,.rewrite 0 [⟨3,4,.negative⟩,⟨0,1,.negative⟩],.rewrite 1 [⟨0,2,.positive⟩,⟨0,1,.negative⟩],.turn 0 10,.rewrite 2 [⟨0,2,.positive⟩,⟨0,1,.negative⟩],.turn 0 9,.rewrite 3 [],.rewrite 0 [⟨2,3,.positive⟩,⟨1,5,.negative⟩],.rewrite 1 [⟨0,1,.positive⟩,⟨1,5,.negative⟩],.rewrite 1 [⟨3,5,.positive⟩,⟨1,3,.negative⟩],.rewrite 1 [⟨1,2,.negative⟩,⟨2,3,.negative⟩],.rewrite 7 [⟨3,5,.positive⟩,⟨0,1,.positive⟩],.rewrite 1 [⟨1,2,.negative⟩,⟨0,2,.positive⟩],.trim 1]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem dualReplay46_checked : dualReplay46.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier
