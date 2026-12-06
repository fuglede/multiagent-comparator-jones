import Proofs.FourteenCrossingSevenSigningBatches

/-! A shortening through a conjugate band presentation. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def dualReplay42 : SevenShortening :=
  ⟨[p 0, p 0, m 1, p 0, p 2, m 1, m 1, p 3, p 2, m 4, m 3, p 5, m 4, p 5], .mirror (.band false [p
    5, p 4, m 5, p 2, p 1, m 2, p 3, p 5, p 4, m 5]
    [⟨0,3,.negative⟩,⟨4,5,.negative⟩,⟨0,3,.negative⟩,⟨1,3,.positive⟩,⟨0,2,.negative⟩,⟨3,4,.negative⟩,⟨2,5,.negative⟩,⟨5,6,.negative⟩,⟨3,5,.positive⟩,⟨1,6,.positive⟩,⟨5,6,.positive⟩,⟨1,3,.positive⟩]
    [.turn 0 10,.rewrite 0 [⟨1,3,.positive⟩,⟨5,6,.positive⟩],.rewrite 1
    [⟨0,3,.negative⟩,⟨5,6,.positive⟩],.turn 0 11,.rewrite 2 [⟨4,6,.negative⟩,⟨5,6,.positive⟩],.turn
    0 10,.rewrite 3 [⟨0,3,.negative⟩,⟨5,6,.positive⟩],.turn 0 9,.rewrite 4
    [⟨1,3,.positive⟩,⟨5,6,.positive⟩],.turn 0 8,.rewrite 5 [⟨0,2,.negative⟩,⟨5,6,.positive⟩],.turn 0
    7,.rewrite 6 [⟨3,4,.negative⟩,⟨5,6,.positive⟩],.turn 0 6,.rewrite 7
    [⟨2,6,.negative⟩,⟨5,6,.positive⟩],.turn 0 5,.rewrite 8 [],.trim 5,.rewrite 8
    [⟨1,2,.positive⟩,⟨2,5,.negative⟩],.rewrite 5 [⟨1,3,.positive⟩,⟨0,1,.negative⟩],.rewrite 6
    [⟨0,3,.negative⟩,⟨0,1,.positive⟩],.rewrite 5 [⟨3,4,.negative⟩,⟨0,2,.negative⟩],.rewrite 1
    [⟨1,2,.positive⟩,⟨0,1,.negative⟩],.rewrite 4 [⟨4,5,.negative⟩,⟨0,1,.positive⟩],.rewrite 4
    [⟨1,2,.positive⟩,⟨3,4,.negative⟩],.rewrite 1 [⟨0,1,.negative⟩,⟨3,4,.negative⟩],.rewrite 1
    [⟨2,5,.negative⟩,⟨3,4,.negative⟩],.rewrite 2 [⟨4,5,.negative⟩,⟨0,3,.negative⟩],.rewrite 8
    [⟨3,5,.negative⟩,⟨3,4,.negative⟩],.trim 4,.rewrite 5 [⟨2,4,.negative⟩,⟨0,1,.negative⟩],.rewrite
    7 [⟨2,4,.negative⟩,⟨1,4,.positive⟩],.trim 2])⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem dualReplay42_checked : dualReplay42.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier
