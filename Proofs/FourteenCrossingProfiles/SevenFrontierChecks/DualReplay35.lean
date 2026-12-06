import Proofs.FourteenCrossingSevenSigningBatches

/-! A shortening through a conjugate band presentation. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def dualReplay35 : SevenShortening :=
  ⟨[p 0, p 0, m 1, p 0, m 2, m 1, p 3, p 2, m 1, p 4, p 3, m 5, p 4, m 5], .reflect (.reverse (.band
    false [p 5]
    [⟨4,6,.negative⟩,⟨4,6,.negative⟩,⟨0,1,.negative⟩,⟨0,2,.negative⟩,⟨3,4,.negative⟩,⟨2,4,.positive⟩,⟨1,2,.positive⟩,⟨4,6,.positive⟩,⟨2,4,.positive⟩,⟨4,5,.positive⟩,⟨5,6,.positive⟩,⟨5,6,.positive⟩]
    [.trim 3,.rewrite 6 [⟨3,5,.negative⟩,⟨3,4,.positive⟩],.rewrite 1
    [⟨4,5,.negative⟩,⟨3,4,.positive⟩],.rewrite 9 [⟨3,5,.negative⟩,⟨3,4,.positive⟩],.rewrite 10
    [⟨4,5,.negative⟩,⟨3,4,.positive⟩],.rewrite 10 [⟨4,5,.negative⟩,⟨2,3,.positive⟩],.rewrite 10
    [⟨3,4,.negative⟩,⟨3,5,.positive⟩],.turn 0 6,.rewrite 0
    [⟨0,1,.negative⟩,⟨3,4,.positive⟩],.rewrite 1 [⟨0,2,.negative⟩,⟨3,4,.positive⟩],.turn 0
    10,.rewrite 2 [⟨2,4,.positive⟩,⟨3,4,.positive⟩],.turn 0 9,.rewrite 3
    [⟨1,2,.positive⟩,⟨3,4,.positive⟩],.turn 0 8,.rewrite 4 [],.rewrite 4
    [⟨0,1,.negative⟩,⟨4,5,.negative⟩],.rewrite 4 [⟨3,5,.positive⟩,⟨1,2,.positive⟩],.rewrite 4
    [⟨0,1,.negative⟩,⟨3,4,.positive⟩],.rewrite 8 [⟨0,1,.negative⟩,⟨3,4,.positive⟩],.rewrite 8
    [⟨0,1,.negative⟩,⟨2,3,.positive⟩],.rewrite 8 [⟨0,2,.negative⟩,⟨1,2,.positive⟩],.trim 1]))⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem dualReplay35_checked : dualReplay35.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier
