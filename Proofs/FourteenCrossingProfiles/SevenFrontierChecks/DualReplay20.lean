import Proofs.FourteenCrossingSevenSigningBatches

/-! A shortening through a conjugate band presentation. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def dualReplay20 : SevenShortening :=
  ⟨[p 0, m 1, p 0, p 2, m 1, m 1, m 1, p 3, p 2, m 4, m 3, p 5, m 4, p 5], .reflect (.band false [p
    5, p 4, p 1, p 0, m 1, p 5, p 3, p 0]
    [⟨3,5,.negative⟩,⟨4,5,.negative⟩,⟨4,6,.negative⟩,⟨3,4,.negative⟩,⟨5,6,.positive⟩,⟨3,5,.positive⟩,⟨0,2,.positive⟩,⟨1,4,.negative⟩,⟨4,6,.negative⟩,⟨3,4,.positive⟩,⟨2,3,.positive⟩,⟨0,6,.positive⟩]
    [.trim 1,.rewrite 1 [⟨1,3,.positive⟩,⟨2,3,.positive⟩],.rewrite 1
    [⟨0,5,.positive⟩,⟨2,3,.positive⟩],.rewrite 1 [⟨3,4,.negative⟩,⟨2,3,.positive⟩],.rewrite 4
    [⟨4,5,.positive⟩,⟨2,3,.negative⟩],.rewrite 10 [⟨4,5,.positive⟩,⟨3,4,.negative⟩],.rewrite 2
    [⟨2,4,.positive⟩,⟨3,4,.negative⟩],.rewrite 10 [⟨2,3,.positive⟩,⟨3,4,.negative⟩],.rewrite 5
    [⟨0,5,.positive⟩,⟨1,3,.positive⟩],.rewrite 1 [⟨3,4,.negative⟩,⟨1,4,.positive⟩],.rewrite 8
    [⟨3,5,.negative⟩,⟨0,1,.positive⟩],.rewrite 1 [⟨0,5,.positive⟩,⟨1,5,.positive⟩],.trim 0,.rewrite
    0 [⟨2,3,.negative⟩,⟨0,4,.positive⟩],.rewrite 9 [⟨2,3,.negative⟩,⟨3,4,.negative⟩],.turn 4 0])⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem dualReplay20_checked : dualReplay20.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier
