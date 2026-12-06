import Proofs.FourteenCrossingSevenSigningBatches

/-! A shortening through a conjugate band presentation. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def dualReplay34 : SevenShortening :=
  ⟨[p 0, p 0, m 1, p 0, m 2, m 1, p 3, p 2, m 4, p 5, m 4, p 3, m 4, p 5], .reverse (.band false [m
    4, p 5, p 4, p 3, p 2, p 1, m 0, m 1, m 2, m 3, m 4, m 5, p 4, p 3, p 2, m 1, m 2, m 3, m 4, m
    1, m 2, m 5, m 0, m 1, m 2, m 3]
    [⟨5,6,.negative⟩,⟨0,5,.negative⟩,⟨0,1,.negative⟩,⟨1,3,.negative⟩,⟨3,5,.negative⟩,⟨5,6,.positive⟩,⟨2,4,.positive⟩,⟨0,2,.positive⟩,⟨1,5,.positive⟩,⟨2,3,.positive⟩,⟨0,6,.positive⟩,⟨2,3,.positive⟩]
    [.rewrite 3 [⟨1,5,.negative⟩,⟨1,3,.negative⟩],.rewrite 11
    [⟨0,5,.negative⟩,⟨0,1,.negative⟩],.rewrite 3 [⟨2,4,.positive⟩,⟨5,6,.positive⟩],.rewrite 1
    [⟨0,2,.positive⟩,⟨5,6,.positive⟩],.rewrite 1 [⟨1,6,.positive⟩,⟨5,6,.positive⟩],.rewrite 4
    [⟨5,6,.negative⟩,⟨2,3,.positive⟩],.rewrite 1 [⟨0,5,.negative⟩,⟨2,3,.positive⟩],.rewrite 1
    [⟨0,5,.negative⟩,⟨2,3,.positive⟩],.rewrite 1 [⟨0,1,.negative⟩,⟨2,3,.positive⟩],.rewrite 1
    [⟨1,3,.negative⟩,⟨1,2,.positive⟩],.trim 4,.rewrite 3 [⟨0,5,.positive⟩,⟨2,3,.positive⟩],.rewrite
    1 [⟨4,5,.negative⟩,⟨2,3,.positive⟩],.rewrite 1 [⟨0,4,.negative⟩,⟨2,3,.positive⟩],.rewrite 1
    [⟨0,4,.negative⟩,⟨2,3,.positive⟩],.rewrite 1 [⟨0,1,.negative⟩,⟨2,3,.positive⟩],.rewrite 1
    [⟨1,3,.negative⟩,⟨1,2,.positive⟩],.rewrite 6 [⟨0,4,.negative⟩,⟨0,5,.positive⟩],.rewrite 10
    [⟨0,5,.negative⟩,⟨4,5,.positive⟩],.rewrite 10 [⟨0,5,.negative⟩,⟨0,1,.positive⟩],.turn 0
    1,.rewrite 0 [⟨4,5,.positive⟩,⟨0,1,.positive⟩],.rewrite 1
    [⟨1,5,.positive⟩,⟨0,1,.positive⟩],.turn 0 10,.rewrite 2 [⟨1,4,.negative⟩,⟨0,1,.positive⟩],.turn
    0 9,.rewrite 3 [⟨1,4,.negative⟩,⟨0,1,.positive⟩],.turn 0 8,.rewrite 4 [],.trim 3,.rewrite 2
    [⟨2,4,.negative⟩,⟨0,2,.positive⟩],.rewrite 3 [⟨1,3,.negative⟩,⟨3,4,.positive⟩],.rewrite 6
    [⟨3,4,.positive⟩,⟨0,2,.positive⟩],.rewrite 7 [⟨3,4,.positive⟩,⟨2,3,.negative⟩],.trim 0])⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem dualReplay34_checked : dualReplay34.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier
