import Proofs.FourteenCrossingSevenSigningBatches

/-! A shortening through a conjugate band presentation. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def dualReplay33 : SevenShortening :=
  ⟨[p 0, p 0, m 1, p 0, m 2, m 1, p 3, p 2, m 4, p 3, m 4, p 5, m 4, p 5], .band false [p 5] [⟨4,6,.negative⟩,⟨2,3,.negative⟩,⟨1,4,.negative⟩,⟨0,1,.negative⟩,⟨1,2,.negative⟩,⟨2,3,.negative⟩,⟨3,4,.positive⟩,⟨0,4,.positive⟩,⟨4,6,.positive⟩,⟨0,2,.positive⟩,⟨2,4,.positive⟩,⟨4,5,.positive⟩,⟨3,6,.positive⟩,⟨5,6,.positive⟩] [.rewrite 13 [⟨4,6,.negative⟩,⟨4,5,.positive⟩],.rewrite 13 [⟨3,4,.negative⟩,⟨3,6,.positive⟩],.rewrite 5 [⟨1,2,.negative⟩,⟨0,2,.negative⟩],.rewrite 13 [⟨1,2,.negative⟩,⟨2,4,.negative⟩],.trim 1,.rewrite 5 [⟨0,1,.positive⟩,⟨3,5,.positive⟩],.rewrite 1 [⟨1,3,.positive⟩,⟨1,5,.positive⟩],.rewrite 1 [⟨3,4,.positive⟩,⟨1,5,.positive⟩],.rewrite 1 [⟨2,3,.negative⟩,⟨1,5,.positive⟩],.rewrite 1 [⟨1,2,.positive⟩,⟨1,5,.positive⟩],.rewrite 0 [⟨2,5,.positive⟩,⟨1,2,.positive⟩],.rewrite 1 [⟨3,4,.positive⟩,⟨1,2,.positive⟩],.turn 0 12,.rewrite 2 [],.trim 5,.rewrite 9 [⟨2,4,.positive⟩,⟨2,3,.negative⟩],.rewrite 1 [⟨1,2,.negative⟩,⟨2,3,.negative⟩],.rewrite 1 [⟨0,1,.negative⟩,⟨2,3,.negative⟩],.rewrite 2 [⟨1,3,.positive⟩,⟨1,2,.negative⟩],.rewrite 9 [⟨1,2,.positive⟩,⟨2,3,.negative⟩],.rewrite 2 [⟨0,3,.positive⟩,⟨1,2,.negative⟩],.rewrite 9 [⟨0,2,.positive⟩,⟨2,3,.negative⟩],.rewrite 8 [⟨0,2,.positive⟩,⟨0,1,.negative⟩],.rewrite 9 [⟨0,1,.positive⟩,⟨1,2,.negative⟩],.rewrite 2 [⟨0,2,.positive⟩,⟨1,2,.negative⟩],.rewrite 9 [⟨0,1,.positive⟩,⟨1,2,.negative⟩],.rewrite 2 [⟨2,3,.negative⟩,⟨1,3,.negative⟩],.rewrite 1 [⟨1,2,.negative⟩,⟨2,3,.negative⟩],.rewrite 1 [⟨0,1,.positive⟩,⟨2,3,.negative⟩],.rewrite 1 [⟨1,2,.positive⟩,⟨2,3,.negative⟩]]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem dualReplay33_checked : dualReplay33.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier
